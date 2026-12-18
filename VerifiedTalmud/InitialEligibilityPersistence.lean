import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 111b:17-18. Rava invokes Rav’s initial eligibility principle and the discussion appeals to even one day of overlapping lives.
MODEL: Model the proposed permanent bar and the verse-based rejection of permanent exclusion in the case at issue. Compare positive overlap with later eligibility, assuming other conditions remain fixed.
-/
namespace Talmud.InitialEligibilityPersistence
open Catalog

def test (v w : Person) (a b : Prop) (n : Nat) := v=«rava» ∧ w=«rav» ∧ ((¬a → ¬b) ∧ (0<n → b))

def attribution17 : List String := ["רבא", "אמר", "בלאו", "הכי", "נמי", "לא", "מצית", "אמרת", "מי", "איכא", "מידי", "דהשתא", "אסירא", "ליה", "ולבתר", "שעתא", "שריא", "והא", "אמר", "רב", "יהודה", "אמר", "רב", "כל", "יבמה", "שאין", "אני", "קורא", "בשעת", "נפילה", "יבמה", "יבא", "עליה", "הרי", "היא", "כאשת", "אח", "שיש", "לו", "בנים", "ואסורה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution17.drop 19).take 2 = ["רב", "יהודה"]) else
  false

theorem criterion (a b : Prop) (n : Nat) (q : test «rava» «rav» a b n) (h : 0<n) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    (a ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«rav»] at * <;> grind

theorem boundary (a : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    (test «rava» «rav» a False 0 ∧ ¬test «rava» «rav» a True 0 ↔ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«rav»] at * <;> grind

end Talmud.InitialEligibilityPersistence
