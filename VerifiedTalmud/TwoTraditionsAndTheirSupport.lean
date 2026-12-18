import VerifiedTalmud.Catalog
/-! 46a:3. Rav Yosef bar Minyumi reports Rav Nahman. Track the baraita about a later challenge at 46a:4 independently of the warning rationale at 46a:5. The text reports a baraita for each version. Count coverage of both rationales without deciding which version governs. -/
namespace Talmud.TwoTraditionsAndTheirSupport
open Catalog

def words : List String := ["תניא", "כלישנא", "קמא", "ותניא", "כלישנא", "בתרא"]

def context46ap2 : List String := ["איכא", "דאמרי", "אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "צריך", "שיאמר", "לה", "הוי", "יודעת", "שמשום", "שם", "רע", "אני", "מוציאך", "ומשום", "נדר", "אני", "מוציאך", "קסבר", "טעמא", "מאי", "כדי", "שלא", "יהו", "בנות", "ישראל", "פרוצות", "בעריות", "ובנדרים", "הלכך", "צריך", "למימר", "לה", "הכי"]
abbrev evidence2139 (challenge warning : Bool) := challenge && warning
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((context46ap2.drop 3).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context46ap2.drop 8).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (c w : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 6 = ["תניא", "כלישנא", "קמא", "ותניא", "כלישנא", "בתרא"]) ∧
    (evidence2139 c w ≠ c ↔ c = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence (c w : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 6 = ["תניא", "כלישנא", "קמא", "ותניא", "כלישנא", "בתרא"]) ∧
    ((c || w) ≠ evidence2139 c w ↔ c ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.TwoTraditionsAndTheirSupport
