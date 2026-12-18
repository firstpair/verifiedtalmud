import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:10. Ravina proposes a further count during plowing. Assume a protected fruit tree and no exception to the prohibition. Keep Ravina unnumbered. Separate the tree’s edible yield from the act of cutting it down. Test only the proposal. -/
namespace Talmud.RavinasFruitTreeAddition
open Catalog

def words : List String := ["מתקיף", "לה", "רבינא", "וליחשוב", "נמי", "הקוצץ", "אילנות", "טובות", "ואזהרתיה", "מהכא", "(דברים", "כ,", "יט)", "כי", "ממנו", "תאכל", "ואותו", "לא", "תכרות"]

abbrev proposed1578 (fruit cut : Bool) := if fruit && cut then 8+1 else 8

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 0).take 8 = ["מתקיף", "לה", "רבינא", "וליחשוב", "נמי", "הקוצץ", "אילנות", "טובות"]) ∧
    (proposed1578 f c = 9 ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 13).take 6 = ["כי", "ממנו", "תאכל", "ואותו", "לא", "תכרות"]) ∧
    (proposed1578 f false = 8) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavinasFruitTreeAddition
