import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 50a:2-5. Rabbi Akiva returns to study after hearing his wife authorize another twelve years.
MODEL: Measure completed years. Compare the intended first return and the extended return, leaving student counts independent.
-/
namespace Talmud.ReturnToStudy
open Catalog

def test (v : Person) (deadline : Nat) (extended : Bool) := v=«rabbi-akiva» ∧ (if extended then 24 else 12)≤deadline

theorem window (n : Nat) :
    test «rabbi-akiva» n false ∧ ¬test «rabbi-akiva» n true ↔ 12≤n ∧ n<24 := by
  simp [test] at * <;> omega

theorem elapsed (n : Nat) (h : test «rabbi-akiva» n false) :
    n-12+(24-n)=12 ↔ n≤24 := by
  simp [test] at * <;> omega

end Talmud.ReturnToStudy
