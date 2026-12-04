module

public import Defs
public import CallBase
public import GraphBridge
public import CallSimplify

@[expose] public section

namespace BBCEM2604

/-- Every instance of MinCRS admits a simple optimal solution (`arXiv:2604.27227v1`, Section 5). -/
def answer : Bool := true

/-- Main target: settle `SimpleOptimalSolutionConjecture` positively (`answer = true`). -/
theorem main_target :
    if answer then SimpleOptimalSolutionConjecture else ¬ SimpleOptimalSolutionConjecture := by
  simp only [answer, ↓reduceIte]
  exact conjecture_of_call_list_simplify call_list_simplify

end BBCEM2604

end
