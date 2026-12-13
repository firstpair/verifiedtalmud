import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 9b:5-6. Rav Yosef challenges the novelty of Shmuel’s proof rule from the regional contrast. The Gemara distinguishes the content of the claim.
MODEL: Represent two proposed grounds for a financial objection in Galilee and test the attempted inference without deciding practice.
-/
namespace Talmud.RegionalClaimInference
open Catalog

def test (v : Person) (first other : Prop) := v=«rav-yosef-b-chiyya» ∧ (first ∨ other)

theorem criterion (f o : Prop) :
    (test «rav-yosef-b-chiyya» f o ∧ ¬f) ↔ o ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f o : Prop) (h : test «rav-yosef-b-chiyya» f o) :
    (f ↔ ¬o) ↔ ¬(f ∧ o) := by
  simp [test] at * <;> grind

end Talmud.RegionalClaimInference
