import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:2:9. Rabbi Jacob bar Idi explains the exclusion of coercion by comparison with consent in marriage.
MODEL: The Hebrew reads בר אידי against English bar Abin. Model consent as necessary for the comparison to apply, leaving other qualifications free. Coercion rules out consent.
-/
namespace Talmud.ConsentExclusionProof
open Catalog

def test (v : Person) (f a c : Prop) := v=«rabbi-yaakov-b-idi» ∧ ((f → ¬a) ∧ (c → a))

theorem criterion (f a : Prop) :
    test «rabbi-yaakov-b-idi» f a True ↔ a ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f a : Prop) :
    test «rabbi-yaakov-b-idi» f a False ∧ ¬test «rabbi-yaakov-b-idi» f a True ↔ ¬a := by
  simp [test] at * <;> grind

end Talmud.ConsentExclusionProof
