import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88a:7. The first flag marks that the meal offering counts as liquid, the second its dry part. As a liquid it cannot teach the rule for dry items. The verse is needed only for its dry part, so it does teach that rule. Ravina is Ravina I. -/
namespace Talmud.DryPartOfTheMealOffering
open Catalog

def words : List String := ["א\"ל", "רב", "אחא", "מדיפתי", "לרבינא", "מנחה", "לחה", "היא", "א\"ל", "לא", "נצרכה", "אלא", "ליבש", "שבה", "איבעית", "אימא", "מנחה", "לגבי", "דם", "כיבש", "דמי"]

abbrev sourceFor (liquid dryPart : Bool) : Bool := !liquid || dryPart

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 3).take 1 = ["מדיפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 4).take 1 = ["לרבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 3 = ["מנחה", "לחה", "היא"]) ∧
    (sourceFor true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 9).take 5 = ["לא", "נצרכה", "אלא", "ליבש", "שבה"]) ∧
    (sourceFor true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DryPartOfTheMealOffering
