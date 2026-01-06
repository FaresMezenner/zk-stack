

include "circomlib/circuits/gates.circom";
include "circomlib/circuits/comparators.circom";


template TrinaryAnd() {
     signal input in[3];
    signal tmp <== in[0]*in[1];
     signal output out <== tmp*in[2];
}


// template to decide whether we copy the column j (out = 1) or no (out = 0)
template IsCopy(j, bits) {
    signal input sp;
    signal input is_push;
    signal input is_pop;
    signal input is_nop;
    signal output out;

    // sanity checks
    is_push + is_pop + is_nop === 1;
    is_push*(1-is_push) === 0;
    is_pop*(1-is_pop) === 0;
    is_nop*(1-is_nop) === 0;

    
    // condition A for copy to be true is that we're in a PUSH (1) or NOP (0) AND sp >= 1 AND column < sp
    // it's cheaper to check sp!=0 rather than sp >=1
    //////////////////////////////////////
    // component spLtOne = LessThan(32);//
    // spLtOne.in[0] <== sp;            //
    // spLtOne.in[1] <== 1;             //
    //////////////////////////////////////
    signal spIsZero <== IsZero()(sp);
    signal spGteOne <== 1-spIsZero;

    signal oneBelowSp <== LessEqThan(bits)([j, sp - 1]);

    component condAGate = TrinaryAnd();
    condAGate.in[0] <== is_push + is_nop;
    condAGate.in[1] <== spGteOne;
    condAGate.in[2] <== oneBelowSp;
    signal condA <== condAGate.out;

    // condition B for copy tp be true is that we're in POP (2) AND sp >= 2 AND column < sp-1

    // it's cheaper to check sp!=0 AND sp!=1 rather than sp >=1
    //////////////////////////////////////
    // component spLtTwo = LessThan(32);//
    // spLtTwo.in[0] <== sp;            //
    // spLtTwo.in[1] <== 2;             //
    //////////////////////////////////////
    signal spIsOne <== IsEqual()([sp, 1]);
    signal spGteTwo <== (1 - spIsZero)* (1 - spIsOne);

    signal twoBelowSp <== LessEqThan(bits)([j, sp - 2]);
    component condBGate = TrinaryAnd();
    condBGate.in[0] <== is_pop;
    condBGate.in[1] <== spGteTwo;
    condBGate.in[2] <== twoBelowSp;
    signal condB <== condBGate.out;

    component outOr = OR();
    outOr.a <== condA;
    outOr.b <== condB;
    out <== outOr.out;
    

} 


template CopyStack(size, bits) {
    signal output out[size];
     signal input sp;
     signal input is_push;
     signal input is_pop;
     signal input is_nop;

    component isCopys[size];

    for (var j = 0; j<size; j++) {
        isCopys[j] = IsCopy(j, bits);
        isCopys[j].sp <== sp;
        isCopys[j].is_nop <== is_nop;
        isCopys[j].is_pop <== is_pop;
        isCopys[j].is_push <== is_push;
        out[j] <== isCopys[j].out;
    }
} 



// here n stands for the size of our matrix representation of the stack
// we want to perform n operation, we assume that all operations will be PUSH, so we put the stack size also to n
template StackBuilder(n) {
    var bits = 4;
    // instructions array, even placements are for operations
    // odd palcements are for operation param 
    signal input instr[2*n];

    signal output stack[n][n];

    signal output sp[n+1];

    var PUSH = 1;
    var POP = 2;
    var NOP = 0;

    // metaTable for instructions 
    signal metaTable[n][4];
    var IS_PUSH = 1;
    var IS_POP = 2;
    var IS_NOP = 0;
    var ARG = 3;

    // defining checkers for sp=0 AND the instr is either push or nop cases checks
    component spIsZero[n];
    signal pushOrNop[n];

    // creating the comparion components matrix for each row of the meta table
    component EqPush[n];
    component EqNop[n];
    component EqPop[n];




    // for branching purposes, we create signals that check if we're at SP or if we're at a push cell 
    component eqSP[n][n];
    signal eqSPAndIsPush[n][n];

    // signals and components for copying
    component CopyStack[n];
    signal previousCellIfShouldCopy[n][n]; // this one acts as intermediate state for when we want to copy AND THEN change the values 



    // create the branching values for each row's sp
    var SAME = 0;
    var INC = 1;
    var DEC = 2;
    signal spBranch[n][3];



    // in what comes we will treat row 0

    // first instruction must be PUSH or NOP
    spIsZero[0] = IsZero();
    spIsZero[0].in <== 0;
    pushOrNop[0] <== (instr[0] - PUSH) * (instr[0] - NOP);
    spIsZero[0].out *pushOrNop[0]  === 0;   


    // if the first instruction is push, we push, otherwise (NOP) we do notthing
    signal isFirstOpPush <== IsEqual()([instr[0], PUSH]);
    stack[0][0] <== isFirstOpPush*instr[1]; // instr[1] is where the first push values resides (in the case of push)
    // initialize the rest of the first stack to be zero
    for (var i = 1; i < n; i++) {
        stack[0][i] <== 0;
    }

    // setting up other 0th row related values
    sp[0] <== 0;
    sp[1] <== isFirstOpPush;
    metaTable[0][IS_PUSH] <== isFirstOpPush;
    metaTable[0][IS_POP] <== 0;
    metaTable[0][IS_NOP] <== 1-isFirstOpPush;
    metaTable[0][ARG] <== instr[1];



    spBranch[0][INC] <== isFirstOpPush*1;
    spBranch[0][SAME] <== (1-isFirstOpPush)*0;
    spBranch[0][DEC] <== 0;

    // setting everything to zero here because the row is already treated
    for (var i = 0; i < n; i++) {
        eqSPAndIsPush[0][i] <== 0;
    }

    // since row 0, we set everything to zero (nothing to copy)
    for (var i=0; i<n; i++) {
        previousCellIfShouldCopy[0][i] <== 0;
    }





    // end of row 0 treatment

    // now the treatment loop

    for (var i = 1; i<n;i++) {

        // defining the meta table values
        metaTable[i][ARG] <== instr[2*i + 1];

        EqPush[i] = IsEqual();
        EqPush[i].in[0] <== PUSH;
        EqPush[i].in[1] <== instr[2*i];
        metaTable[i][IS_PUSH] <== EqPush[i].out;

        EqPop[i] = IsEqual();
        EqPop[i].in[0] <== POP;
        EqPop[i].in[1] <== instr[2*i];
        metaTable[i][IS_POP] <== EqPop[i].out;

        EqNop[i] = IsEqual();
        EqNop[i].in[0] <== NOP;
        EqNop[i].in[1] <== instr[2*i];
        metaTable[i][IS_NOP] <== EqNop[i].out;

        // checking that we're not pushing empty stack
        spIsZero[i] = IsZero();
        spIsZero[i].in <== sp[i];
        // the one-hotness is guranteed because we us IsEqual to create the meat table values, not more than one can have its value as 1
        pushOrNop[i] <== (1 - metaTable[i][IS_PUSH]) * (1 - metaTable[i][IS_NOP]);
        spIsZero[i].out *pushOrNop[i]  === 0;   



        // constraining the arg to 0 in the case of NOP and POP to have canonical execution traces
        (metaTable[i][IS_POP] + metaTable[i][IS_NOP])*metaTable[i][ARG] === 0;

        // copying the matrix
        CopyStack[i] = CopyStack(n, bits);
        CopyStack[i].sp <== sp[i];
        CopyStack[i].is_nop <== metaTable[i][IS_NOP];
        CopyStack[i].is_pop <== metaTable[i][IS_POP];
        CopyStack[i].is_push <== metaTable[i][IS_PUSH];

        for (var j = 0; j<n; j++) {
            previousCellIfShouldCopy[i][j] <== CopyStack[i].out[j]*stack[i-1][j];
        }


        // updating the matrix
        for (var j = 0; j<n; j++) {
            eqSP[i][j] = IsEqual();
            eqSP[i][j].in[0] <== j;
            eqSP[i][j].in[1] <== sp[i];

            eqSPAndIsPush[i][j] <== eqSP[i][j].out*metaTable[i][IS_PUSH];
            // this treats both the cases of writing the pushed value, and removing non pushed ones, because previousCellIfShouldCopy is built using IsCopy, which sets to 0 non needed valeus
            stack[i][j] <== metaTable[i][ARG]*eqSPAndIsPush[i][j] +   previousCellIfShouldCopy[i][j];
        }


        // updating sp:

        spBranch[i][INC] <== metaTable[i][IS_PUSH]*(sp[i] + 1);
        spBranch[i][SAME] <== metaTable[i][IS_NOP]*(sp[i] );
        spBranch[i][DEC] <== metaTable[i][IS_POP]*(sp[i] - 1);


        // here we will defined the branching values
        sp[i+1] <== spBranch[i][INC] + spBranch[i][SAME] + spBranch[i][DEC];
        




    }



}



component main = StackBuilder(3);

/* INPUT = {
  "instr": [1, 16, 1, 20, 1, 22]
} */