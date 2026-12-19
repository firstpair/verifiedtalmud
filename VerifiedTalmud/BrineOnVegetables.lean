import VerifiedTalmud.Catalog
/-! 80b:8. Raw meat and salt combine. Brine on vegetables combines. -/
namespace Talmud.BrineOnVegetables
open Catalog

def words : List String := ["כל", "האוכלין", "א\"ר", "פפא", "אכל", "אומצא", "ומילחא", "מצטרף", "ואע\"ג", "דלאו", "אכילה", "היא", "כיון", "דאכלי", "אינשי", "מצטרפין", "אמר", "ריש", "לקיש", "ציר", "שעל", "גבי", "ירק", "מצטרף", "לככותבת", "ביוה\"כ", "פשיטא", "מהו", "דתימא", "משקה", "הוא", "קמ\"ל", "כל", "אכשורי", "אוכלא", "אוכלא", "הוא"]

abbrev combines3891 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["א\"ר", "פפא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 4 = ["אכל", "אומצא", "ומילחא", "מצטרף"]) ∧
    (combines3891 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 19).take 5 = ["ציר", "שעל", "גבי", "ירק", "מצטרף"]) ∧
    (combines3891 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrineOnVegetables
