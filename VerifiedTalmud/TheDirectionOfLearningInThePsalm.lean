import VerifiedTalmud.Catalog
/-! 107a:1. The exposition across 106b and 107a takes bread as Torah. Ordered pairs record teacher then student. In David’s final description Ahithophel receives instruction from David. David first called Ahithophel his teacher and then his equal. Comparing the two unequal descriptions on either side of that middle stage reverses the roles. -/
namespace Talmud.TheDirectionOfLearningInThePsalm
open Catalog

def words : List String := ["אוכל", "לחמי", "הגדיל", "עלי", "עקב"]

abbrev relation830 : List (Person × Person) := [(«achitofel»,«king-david»), («king-david»,«achitofel»)]

def inPassage (p : Person) : Bool :=
  if p = «achitofel» then decide ((words.drop 0).take 1 = ["אוכל"]) else
  if p = «king-david» then decide ((words.drop 1).take 1 = ["לחמי"]) else
  false

theorem textualCase  :
    (inPassage «achitofel» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 0).take 2 = ["אוכל", "לחמי"]) ∧
    (relation830.getLast? = some («king-david»,«achitofel»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «achitofel» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 0).take 5 = ["אוכל", "לחמי", "הגדיל", "עלי", "עקב"]) ∧
    (relation830.reverse = relation830.map Prod.swap ∧ relation830.head? ≠ relation830.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDirectionOfLearningInThePsalm
