import VerifiedTalmud.Catalog
/-! 17b:2. For Rabbi Yosei HaGelili precision is possible by Heaven and all the more by man; for the Rabbis it is impossible by Heaven, and the school of Rabbi Yannai asks about man, which the model leaves open as true. The flags mark his view and precision by Heaven. Rabbi Yosei HaGelili; anyone the model marks as holding it is he. The question is from the school of Rabbi Yannai. -/
namespace Talmud.PrecisionByHeavenAndByMan
open Catalog

def words : List String := ["גמ׳", "אמרי", "דבי", "רבי", "ינאי", "לרבי", "יוסי", "הגלילי", "שמעינן", "ליה", "דאמר", "אפשר", "לצמצם", "בידי", "שמים", "וכ\"ש", "בידי", "אדם", "ורבנן", "בידי", "שמים", "אי", "אפשר", "לצמצם", "בידי", "אדם", "מאי"]

abbrev precise (galileanView byHeaven : Bool) : Bool := galileanView || !byHeaven
abbrev holds (p : Person) : Bool := decide (p = «rabbi-yose-hagelili»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 5).take 3 = ["לרבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 2).take 3 = ["דבי", "רבי", "ינאי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 7 = ["אפשר", "לצמצם", "בידי", "שמים", "וכ\"ש", "בידי", "אדם"]) ∧
    (precise true h = true ∧ precise false true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 1).take 7 = ["אמרי", "דבי", "רבי", "ינאי", "לרבי", "יוסי", "הגלילי"]) ∧
    (∀ p : Person, holds p = true → p = «rabbi-yose-hagelili») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.PrecisionByHeavenAndByMan
