import VerifiedTalmud.Catalog
/-! 140a:17. Mar Ukva prescribed three shekels over three days; two were drunk, one remained for Shabbat morning. A person may drink a kav or two of it and need not be concerned; the model sets the allowance at two kav. -/
namespace Talmud.ThreeShekelsOfAsafoetidaInThreeDays
open Catalog

def words : List String := ["למאי", "עבדי", "ליה", "ליוקרא", "דליבא", "רב", "אחא", "בר", "יוסף", "חש", "ביוקרא", "דליבא", "אתא", "לקמיה", "דמר", "עוקבא", "א\"ל", "זיל", "שתי", "תלתא", "תיקלי", "חילתתא", "בתלתא", "יומי", "אזל", "אישתי", "חמשא", "בשבת", "ומעלי", "שבת", "לצפרא", "אזל", "שאל", "בי", "מדרשא", "אמרו", "ליה", "תנא", "דבי", "רב", "אדא", "ואמרי", "לה", "תנא", "דבי", "מר", "בר", "רב", "אדא", "שותה", "אדם", "קב", "או", "קביים", "ואינו", "חושש"]

abbrev doseLeft (prescribed taken : Nat) : Nat := prescribed - taken
abbrev withinAllowance (kavs limit : Nat) : Bool := decide (kavs ≤ limit)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yosef» then decide ((words.drop 6).take 3 = ["אחא", "בר", "יוסף"]) else
  if p = «mar-ukva» then decide ((words.drop 14).take 2 = ["דמר", "עוקבא"]) else
  false

theorem textualCase (p t : Nat) :
    (inPassage «rav-aha-b-yosef» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 17).take 7 = ["זיל", "שתי", "תלתא", "תיקלי", "חילתתא", "בתלתא", "יומי"]) ∧
    (p = 3 → t = 2 → doseLeft p t = 1) := by
  refine ⟨by decide, ?_⟩
  unfold doseLeft
  omega

theorem consequence  :
    (inPassage «rav-aha-b-yosef» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 49).take 7 = ["שותה", "אדם", "קב", "או", "קביים", "ואינו", "חושש"]) ∧
    (withinAllowance 2 2 = true ∧ withinAllowance 3 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeShekelsOfAsafoetidaInThreeDays
