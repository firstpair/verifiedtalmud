import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 7a:10-12. Rav Nahman objects that the procedure entails three priests, met by reference to thirteen in the daily service.
MODEL: Test an objection based only on a uniform upper limit on staffing. The counterexample does not assert that thirteen actually serve the meal offering.
-/
namespace Talmud.PriestCountObjection
open Catalog

def test (v : Person) (c : Nat) := v=«rav-nachman-b-yaakov» ∧ (13≤c)

theorem criterion (c : Nat) (h : test «rav-nachman-b-yaakov» c) :
    3≤c ∧ 10≤c-3 := by
  simp [test] at * <;> grind

theorem boundary (c k : Nat) (h : test «rav-nachman-b-yaakov» c) :
    (c-k<3) → ¬test «rav-nachman-b-yaakov» (c-k) ∧ 10<k := by
  simp [test] at * <;> grind

end Talmud.PriestCountObjection
