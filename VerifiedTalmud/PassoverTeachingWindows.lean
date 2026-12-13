import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 12b:13. Rava invokes the thirty-day Passover study period and quotes Rabban Shimon ben Gamliel’s two weeks.
MODEL: Use positive days remaining before the festival, with inclusive starting boundaries of thirty and fourteen. Compare the study windows without deciding the later concern about observance.
-/
namespace Talmud.PassoverTeachingWindows
open Catalog

def test (v : Person) (d : Nat) := 0<d ∧ (v=«rava» ∧ d≤30 ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ d≤14)

theorem criterion (d : Nat) :
    test «rava» d ∧ ¬test «rabban-shimon-b-gamliel-(ii)» d ↔ 15≤d ∧ d≤30 := by
  simp [test,«rava»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (d k : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» d) :
    test «rava» (d+k) ∧ ¬test «rabban-shimon-b-gamliel-(ii)» (d+k) ↔ 14-d<k ∧ k≤30-d := by
  simp [test,«rava»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.PassoverTeachingWindows
