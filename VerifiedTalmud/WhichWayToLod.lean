import VerifiedTalmud.Catalog
/-! 53b:24. He asked which way to go to Lod, in four Hebrew words. The Sages said not to talk much with a woman; she says two words would have done, half his question. -/
namespace Talmud.WhichWayToLod
open Catalog

def words : List String := ["רבי", "יוסי", "הגלילי", "הוה", "קא", "אזיל", "באורחא", "אשכחה", "לברוריה", "אמר", "לה", "באיזו", "דרך", "נלך", "ללוד", "אמרה", "ליה", "גלילי", "שוטה", "לא", "כך", "אמרו", "חכמים", "אל", "תרבה", "שיחה", "עם", "האשה", "היה", "לך", "לומר", "באיזה", "ללוד"]

abbrev longQuestion : List String := ["which", "way", "shall we go", "to Lod"]
abbrev shortQuestion : List String := ["which", "to Lod"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "הגלילי", "הוה"]) else
  if p = «beruriah» then decide ((words.drop 7).take 2 = ["אשכחה", "לברוריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «beruriah» = true ∧
     (words.drop 11).take 4 = ["באיזו", "דרך", "נלך", "ללוד"]) ∧
    (longQuestion.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «beruriah» = true ∧
     (words.drop 28).take 5 = ["היה", "לך", "לומר", "באיזה", "ללוד"]) ∧
    (shortQuestion.length = 2 ∧ shortQuestion.length * 2 = longQuestion.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichWayToLod
