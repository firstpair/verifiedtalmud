import VerifiedTalmud.Catalog
/-! 80a:6–8. EVIDENCE Distinguish impurity of dough from authority to burn teruma. Record each question with its own pair of respondents. -/
namespace Talmud.DoughPresumption
open Catalog

inductive Question where | impure | burn deriving DecidableEq
def replies : List (Question × Option Person × Bool) :=
  [(.impure,some «rabbi-meir»,false),(.impure,none,true),(.burn,some «rabbi-shimon-b-lakish»,true),(.burn,some «rabbi-yochanan-b-napacha»,false)]

theorem distinguish (q : Question) (b : Bool) :
    (q,some «rabbi-yochanan-b-napacha»,b) ∈ replies ↔ q = .burn ∧ b = false := by
  cases q <;> cases b <;> decide

theorem twoIssues :
    (Question.impure,none,true) ∈ replies ∧ (Question.burn,some «rabbi-yochanan-b-napacha»,false) ∈ replies ∧
    (Question.impure,some «rabbi-meir»,false) ∈ replies ∧ (Question.burn,some «rabbi-shimon-b-lakish»,true) ∈ replies := by decide

end Talmud.DoughPresumption
