import VerifiedTalmud.Catalog
/-! 104b:13. Rabba asks Rav Huna whether he heard “there is a derivation” or “they will be paid”. The pair gives questioner then respondent. He confirms the first reading, explaining that the additional wording of the verses supplies the derivation. -/
namespace Talmud.RabbaAsksWhichWordsHunaUsed
open Catalog

def words : List String := ["ויתיב", "רב", "הונא", "וקאמר", "להא", "שמעתא", "א\"ל", "רבה", "בריה", "יש", "תלמוד", "קאמר", "מר", "או", "ישתלמו", "קאמר", "מר", "א\"ל", "יש", "תלמוד", "קאמינא", "ומריבויא", "דקראי", "אמרי"]

abbrev dialogue : Person × Person := («rabbah-b-rav-huna»,«rav-huna»)
abbrev alternatives := ["יש תלמוד","ישתלמו"]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 7).take 2 = ["רבה", "בריה"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 9).take 8 = ["יש", "תלמוד", "קאמר", "מר", "או", "ישתלמו", "קאמר", "מר"]) ∧
    (dialogue = («rabbah-b-rav-huna»,«rav-huna») ∧ alternatives.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 18).take 6 = ["יש", "תלמוד", "קאמינא", "ומריבויא", "דקראי", "אמרי"]) ∧
    (alternatives.head? = some "יש תלמוד" ∧ alternatives.head? ≠ some "ישתלמו") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbaAsksWhichWordsHunaUsed
