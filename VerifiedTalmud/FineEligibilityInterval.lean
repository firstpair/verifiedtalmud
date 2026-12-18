import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 26b:5-6. Rabbi Meir’s threshold for the fine is contrasted with the Sages’ earlier one.
MODEL: Use ordered time units with the Sages’ threshold a no later than the first maturity marker b and full maturity c. Model only the stated eligibility window.
-/
namespace Talmud.FineEligibilityInterval
open Catalog

def test (v : Person) (r : Prop) (a b c t : Nat) := v=«rabbi-meir» ∧ (a≤b ∧ b≤c ∧ t<c ∧ (r ∧ b≤t ∨ ¬r ∧ a≤t))

def attribution5 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "זו", "דברי", "ר\"מ", "אבל", "חכמים", "אמרו", "יש", "קנס", "במקום", "מכר", "דתניא", "קטנה", "מבת", "יום", "אחד", "עד", "שתביא", "ב'", "שערות", "יש", "לה", "מכר", "ואין", "לה", "קנס", "משתביא", "ב'", "שערות", "עד", "שתיבגר", "יש", "לה", "קנס", "ואין", "לה", "מכר", "דברי", "רבי", "מאיר", "שהיה", "רבי", "מאיר", "אומר", "כל", "מקום", "שיש", "מכר", "אין", "קנס", "וכל", "מקום", "שיש", "קנס", "אין", "מכר"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution5.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution5.drop 4).take 3 = ["אמר", "רב", "זו"]) else
  false

theorem criterion (a b c t : Nat) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true) ∧
    (test «rabbi-meir» False a b c t ∧ ¬test «rabbi-meir» True a b c t ↔ a≤t ∧ t<b ∧ b≤c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b c t : Nat) (q : test «rabbi-meir» True a b c t) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true) ∧
    (test «rabbi-meir» False a b c t ∧ (c-a)-(c-b)=b-a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FineEligibilityInterval
