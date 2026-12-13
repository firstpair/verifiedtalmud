import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 88a:1-3. Rav Shesha requires two witnesses to the same payment and Rav Ashi adds notice to meet the two-contract objection.
MODEL: Let a and b mark each witness seeing the later transfer and n notice identifying the earlier one. Test the proposed evidentiary safeguards alone.
-/
namespace Talmud.SheishaWitnessPair
open Catalog

def test (v : Person) (a b n : Prop) := a ∧ b ∧ (v=«rav-shesha-b-rav-idi» ∨ v=«rav-ashi» ∧ n)

theorem criterion (a b n : Prop) :
    test «rav-shesha-b-rav-idi» a b n ∧ ¬test «rav-ashi» a b n ↔ a ∧ b ∧ ¬n := by
  simp [test,«rav-shesha-b-rav-idi»,«rav-ashi»] at * <;> grind

theorem boundary (a n : Prop) :
    test «rav-ashi» a True n ∧ ¬test «rav-ashi» a False n ↔ a ∧ n := by
  simp [test,«rav-shesha-b-rav-idi»,«rav-ashi»] at * <;> grind

end Talmud.SheishaWitnessPair
