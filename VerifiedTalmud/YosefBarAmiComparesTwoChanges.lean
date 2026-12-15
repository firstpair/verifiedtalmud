import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:9. Separate a change of offering designation from a change of owner, preserving the prefixed comparison in the second phrase. The final verb announces an answer. Check the remainder after both cases without importing the following argument. -/
namespace Talmud.YosefBarAmiComparesTwoChanges
open Catalog

def words : List String := ["רב", "יוסף", "בר", "אמי", "רמי", "שינוי", "קודש", "אשינוי", "בעלים", "ומשני"]

abbrev firstChange := (words.drop 5).take 2
abbrev secondChange := (words.drop 7).take 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-ami» then decide ((words.drop 0).take 4 = ["רב", "יוסף", "בר", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-bar-ami» = true ∧
     (words.drop 0).take 9 = ["רב", "יוסף", "בר", "אמי", "רמי", "שינוי", "קודש", "אשינוי", "בעלים"]) ∧
    (firstChange = ["שינוי","קודש"] ∧ secondChange = ["אשינוי","בעלים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-bar-ami» = true ∧
     (words.drop 5).take 5 = ["שינוי", "קודש", "אשינוי", "בעלים", "ומשני"]) ∧
    (words.drop 9 = ["ומשני"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefBarAmiComparesTwoChanges
