import VerifiedTalmud.Catalog
/-! 21a:1. In 20b:23–24 Beit Shammai and Beit Hillel give general answers. Rabbi Yishmael son of Rabbi Yose adds a distinction. The first two flags indicate that the earlier schools already addressed the proposed distinction. Compare an automatic preference for a split ruling with the common-ground test used to explain this exchange. -/
namespace Talmud.AThirdViewThatDoesNotDecide
open Catalog

def words : List String := ["אין", "הכרעת", "שלישית", "מכרעת"]

def context20bp23 : List String := ["ותקלה", "עצמה", "תנאי", "היא", "דתניא", "חבית", "של", "יין", "של", "תרומה", "שנטמאת", "ב\"ש", "אומרים", "תשפך", "חבל", "ובית", "הלל", "אומרים", "תעשה", "זילוף"]
def context20bp24 : List String := ["אמר", "רבי", "ישמעאל", "ברבי", "יוסי", "אני", "אכריע", "בשדה", "תשפך", "חבל", "בבית", "תעשה", "זילוף", "איכא", "דאמרי", "בחדש", "תשפך", "חבל", "בישן", "תעשה", "זילוף", "אמרו", "לו"]
abbrev compromise2081 (first second distinguishes : Bool) := first && second && distinguishes
def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((context20bp23.drop 11).take 1 = ["ב\"ש"]) else
  if p = «hillel» then decide ((context20bp23.drop 15).take 2 = ["ובית", "הלל"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((context20bp24.drop 1).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 0).take 4 = ["אין", "הכרעת", "שלישית", "מכרעת"]) ∧
    (compromise2081 false false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b d : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 0).take 4 = ["אין", "הכרעת", "שלישית", "מכרעת"]) ∧
    (compromise2081 a b d ≠ d ↔ d = true ∧ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases d <;> decide

end Talmud.AThirdViewThatDoesNotDecide
