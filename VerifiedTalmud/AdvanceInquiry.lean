import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 5b:8-9. Rabban Shimon ben Gamliel’s two weeks stand against thirty days for Passover questions.
MODEL: Interpret weeks as fourteen days and compare inclusive windows before the festival, distinct from the three-day preparation case.
-/
namespace Talmud.AdvanceInquiry
open Catalog

def test (v : Person) (before : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ 1≤before ∧ before≤14

theorem difference (n : Nat) :
    ((1≤n ∧ n≤30) ∧ ¬test «rabban-shimon-b-gamliel-(ii)» n) ↔ 15≤n ∧ n≤30 := by
  simp [test] at * <;> omega

theorem enter (d n : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» (d-n) ↔ d-14≤n ∧ n<d := by
  simp [test] at * <;> omega

end Talmud.AdvanceInquiry
