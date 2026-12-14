import VerifiedTalmud.Catalog
/-! 132b:8–10. Match each example to the property mentioned in the report, without assuming a general restriction on other fines. A cloak alone identifies Rav Nahman bar Yitzhak’s example among these two reports. -/
namespace Talmud.HuzalNoticeQuestion
open Catalog

def paragraph8 : List String := ["אמר", "רב", "חסדא", "האי", "כהנא", "דלא", "מפריש", "מתנתא", "ליהוי", "בשמתא", "דאלהי", "ישראל", "אמר", "רבה", "בר", "רב", "שילא", "הני", "טבחי", "דהוצל", "קיימי", "בשמתא", "דרב", "חסדא", "הא", "עשרים", "ותרתין", "שנין"]
def paragraph9 : List String := ["למאי", "הלכתא", "אילימא", "דתו", "לא", "משמתינן", "להו", "והא", "תניא", "במה", "דברים", "אמורים", "במצות", "לא", "תעשה", "אבל", "במצות", "עשה", "כגון", "אומרים", "לו", "עשה", "סוכה", "ואינו", "עושה", "לולב", "ואינו", "עושה", "עשה", "ציצית", "ואינו", "עושה", "מכין", "אותו", "עד", "שתצא", "נפשו"]
def paragraph10 : List String := ["אלא", "דקנסינן", "להו", "בלא", "אתרייתא", "כי", "הא", "דרבא", "קניס", "אטמא", "רב", "נחמן", "בר", "יצחק", "קניס", "גלימא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def reportedFine (p : Person) (thigh cloak : Bool) : Prop := (p = «rava» ∧ thigh = true) ∨ (p = «rav-nahman-b-yitzhak» ∧ cloak = true)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «rava» then decide ((words.drop 72).take 1 = ["דרבא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 76).take 1 = ["נחמן"]) else
  false

theorem textualCase (t c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 66).take 4 = ["דקנסינן", "להו", "בלא", "אתרייתא"] ∧
     (words.drop 72).take 3 = ["דרבא", "קניס", "אטמא"]) ∧
    (reportedFine «rava» t c ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  simp [reportedFine, show «rava» ≠ «rav-nahman-b-yitzhak» by decide]

theorem consequence (p : Person) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 75).take 6 = ["רב", "נחמן", "בר", "יצחק", "קניס", "גלימא"]) ∧
    (reportedFine p false true ↔ p = «rav-nahman-b-yitzhak») := by
  refine ⟨by decide, ?_⟩
  simp [reportedFine]

end Talmud.HuzalNoticeQuestion
