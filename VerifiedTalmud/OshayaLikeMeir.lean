import VerifiedTalmud.Catalog
/-! 53a:16. A false value records the statement that colleagues could not reach the end of his thought. The comparison is made within each one’s own generation. -/
namespace Talmud.OshayaLikeMeir
open Catalog

def words : List String := ["א\"ר", "יוחנן", "רבי", "אושעיא", "בריבי", "בדורו", "כר'", "מאיר", "בדורו", "מה", "רבי", "מאיר", "בדורו", "לא", "יכלו", "חבריו", "לעמוד", "על", "סוף", "דעתו", "אף", "רבי", "אושעיא", "לא", "יכלו", "חבריו", "לעמוד", "על", "סוף", "דעתו"]

abbrev fathomed (p : Person) : Bool := !(decide (p = «rabbi-oshaya») || decide (p = «rabbi-meir»))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 1 = ["אושעיא"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 11 = ["מה", "רבי", "מאיר", "בדורו", "לא", "יכלו", "חבריו", "לעמוד", "על", "סוף", "דעתו"]) ∧
    (fathomed «rabbi-meir» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 10 = ["אף", "רבי", "אושעיא", "לא", "יכלו", "חבריו", "לעמוד", "על", "סוף", "דעתו"]) ∧
    (fathomed «rabbi-oshaya» = fathomed «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OshayaLikeMeir
