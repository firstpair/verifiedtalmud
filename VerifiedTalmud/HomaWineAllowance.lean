import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 65a:9. The flag records whether the late husband used to drink wine. Rava refers to Abaye as Naḥmani. Compare Rava’s recollection with Ḥoma’s reply under the same rule. -/
namespace Talmud.HomaWineAllowance
open Catalog

def words : List String := ["חומא", "דביתהו", "דאביי", "אתאי", "לקמיה", "דרבא", "אמרה", "ליה", "פסוק", "לי", "מזוני", "פסק", "לה", "פסוק", "לי", "חמרא", "א\"ל", "ידענא", "ביה", "בנחמני", "דלא", "הוה", "שתי", "חמרא", "אמרה", "ליה", "חיי", "דמר", "דהוי", "משקי", "ליה", "בשופרזי", "כי", "האי", "בהדי", "דקא", "מחויא", "ליה", "איגלי", "דרעא", "נפל", "נהורא", "בבי", "דינא"]

abbrev wineAllowance (husbandDrank : Bool) := husbandDrank

def inPassage (p : Person) : Bool :=
  if p = «homa-wife-of-abaye» then decide ((words.drop 0).take 1 = ["חומא"]) else
  if p = «abaye» then decide ((words.drop 2).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["דרבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «homa-wife-of-abaye» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["ידענא", "ביה", "בנחמני", "דלא", "הוה", "שתי", "חמרא"]) ∧
    (wineAllowance d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «homa-wife-of-abaye» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 6 = ["חיי", "דמר", "דהוי", "משקי", "ליה", "בשופרזי"]) ∧
    (wineAllowance a ≠ wineAllowance b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HomaWineAllowance
