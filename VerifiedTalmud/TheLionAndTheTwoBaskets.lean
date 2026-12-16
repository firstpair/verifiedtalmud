import VerifiedTalmud.Catalog
/-! 32a:9. The two descriptions use an identical phrase for standing over a basket. The surrounding argument concerns the effects of abundance. The negative clause names straw. After the contrast marker the final noun switches to meat, the satiating food in the parable. -/
namespace Talmud.TheLionAndTheTwoBaskets
open Catalog

def words : List String := ["אמרי", "דבי", "ר'", "ינאי", "אין", "ארי", "נוהם", "מתוך", "קופה", "של", "תבן", "אלא", "מתוך", "קופה", "של", "בשר"]

abbrev straw140 := (words.drop 7).take 4
abbrev meat140 := words.drop 12

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 2 = ["ר'", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 4 = ["אמרי", "דבי", "ר'", "ינאי"] ∧
     (words.drop 4).take 7 = ["אין", "ארי", "נוהם", "מתוך", "קופה", "של", "תבן"]) ∧
    (straw140.take 3 = meat140.take 3 ∧ straw140.take 3 = ["מתוך","קופה","של"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 10).take 6 = ["תבן", "אלא", "מתוך", "קופה", "של", "בשר"]) ∧
    (straw140.drop 3 = ["תבן"] ∧ words[11]? = some "אלא" ∧ meat140.drop 3 = ["בשר"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLionAndTheTwoBaskets
