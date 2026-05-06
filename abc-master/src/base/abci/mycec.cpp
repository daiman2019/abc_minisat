// 引入MiniSat核心头文件
#include "minisat/core/Solver.h"
#include "minisat/utils/System.h"
#include "minisat/core/SolverTypes.h"
#include "minisat/mtl/Vec.h"
#include "base/abc/abc.h"

using namespace Minisat;
extern "C"
int AddNode2SolverCnf(Abc_Ntk_t *pMiter) 
{
    int i,nLiterals,nClauses,Number,pvars[2];
    int OutVar,Povar,*pVarNums;
    Abc_Obj_t * pNode;
    vec<Lit> lits;
    Solver* pSolver = new Solver();
    // count the number of literals and clauses
    nLiterals = 1 + 7 * Abc_NtkNodeNum(pMiter) + Abc_NtkCoNum( pMiter ) + 3;
    nClauses = 1 + 3 * Abc_NtkNodeNum(pMiter) + Abc_NtkCoNum( pMiter ) + 1;
    pVarNums = ABC_ALLOC( int, Abc_NtkObjNumMax(pMiter) );
    //variables
    Number = 0;
    pVarNums[Abc_AigConst1(pMiter)->Id] = Number++;
    pSolver->newVar();

    Abc_NtkForEachObj(pMiter,pNode,i)
    {
        if(Abc_ObjIsPi(pNode) ||Abc_ObjIsNode(pNode)  ||Abc_ObjIsPo(pNode) )
        {
            pVarNums[pNode->Id] = Number++;
            pSolver->newVar();
        }
    }
    // Abc_NtkForEachPi( pMiter, pNode, i )
    // {
    //     pVarNums[pNode->Id] = Number++;
    //     pSolver->newVar();
    // }
    // Abc_NtkForEachNode( pMiter, pNode, i ) 
    // {
    //     pVarNums[pNode->Id] = Number++;
    //     pSolver->newVar();
    // }
    // Abc_NtkForEachPo(pMiter,pNode,i)
    // {
    //     pVarNums[pNode->Id] = Number++;
    //     pSolver->newVar();
    // }
    //const
    // lits.clear();
    // OutVar   = pVarNums[ Abc_AigConst1(pMiter)->Id ];
    // lits.push(mkLit(OutVar));
    // pSolver->addClause_(lits);
    
    //add variables and clause
    Abc_NtkForEachNode( pMiter, pNode, i ) 
    {
        lits.clear();
        OutVar   = pVarNums[ pNode->Id ];
        pvars[0] = pVarNums[ Abc_ObjFanin0(pNode)->Id ];
        pvars[1] = pVarNums[ Abc_ObjFanin1(pNode)->Id ];

        // in0 & in1 -> out === out | ~in0 |~in1
        lits.push(mkLit(OutVar));
        lits.push(Abc_ObjFaninC0(pNode)?mkLit(pvars[0]):~mkLit(pvars[0]));
        lits.push(Abc_ObjFaninC1(pNode)?mkLit(pvars[1]):~mkLit(pvars[1]));
        pSolver->addClause_(lits);
        
        // ~out|in0
        lits.clear();
        lits.push(~mkLit(OutVar));
        lits.push(Abc_ObjFaninC0(pNode)?~mkLit(pvars[0]):mkLit(pvars[0]));
        pSolver->addClause_(lits);
        // ~out|in1
        lits.clear();
        lits.push(~mkLit(OutVar));
        lits.push(Abc_ObjFaninC1(pNode)?~mkLit(pvars[1]):mkLit(pvars[1]));
        pSolver->addClause_(lits);
    }
    //Po
    Abc_NtkForEachPo( pMiter, pNode, i )
    {
        OutVar = pVarNums[ Abc_ObjFanin0(pNode)->Id ];
        Povar = pVarNums[ pNode->Id ];

        lits.clear();
        lits.push(Abc_ObjFaninC0(pNode)? mkLit(OutVar):~mkLit(OutVar));
        lits.push(mkLit(Povar));
        pSolver->addClause_(lits);

        lits.clear();
        lits.push(Abc_ObjFaninC0(pNode)? ~mkLit(OutVar):mkLit(OutVar));
        lits.push(~mkLit(Povar));
        pSolver->addClause_(lits);
    }
    //约束Miter输出为1
    lits.clear();
    lits.push(mkLit(Povar));
    pSolver->addClause_(lits);
    abctime clk = Abc_Clock();
    //result
    vec<Lit> dummy;
    limitTime(100);
    lbool result = pSolver->solveLimited(dummy);
    //bool result = pSolver->solve();
    Abc_PrintTime(1,"Time",Abc_Clock()-clk);
    delete pSolver;
    // 解析结果
    if (result == l_False) //l_False
    {
        printf("Equivalence Check: EQUIVALENT (UNSAT)\n");
        return 0; // 等价
    } 
    else if (result == l_True) //l_True
    {
        printf("Equivalence Check: NOT EQUIVALENT (SAT)\n");
        return 1; // 不等价
    } 
    else 
    {
        printf("Equivalence Check: UNKNOWN (timeout/limit)\n");
        return -1; // 未知
    }
}