import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17a:10. The formula continues at 17b:1 with Tavi the bird hunter reporting Shmuel. The decree treats growth from teruma as teruma. Compare the rule before and after including growth. Only an item outside the original class but grown from it changes status under this criterion. -/
namespace Talmud.TaviAddsTerumaGrowth
open Catalog

def words : List String := ["ואידך", "אמר"]

def context17bp1 : List String := ["טבי", "רישבא", "אמר", "שמואל", "אף", "גידולי", "תרומה", "תרומה", "בו", "ביום", "גזרו", "מ\"ט", "א\"ר", "חנינא", "גזירה", "משום", "תרומה", "טהורה", "ביד", "ישראל"]
def protectedStatus (decree originallyTeruma grownFromTeruma : Bool) :=
  originallyTeruma || (decree && grownFromTeruma)
def inPassage (p : Person) : Bool :=
  if p = «tavi-rishba-shabbat-17b» then decide ((context17bp1.drop 0).take 2 = ["טבי", "רישבא"]) else
  if p = «shmuel-(amora)» then decide ((context17bp1.drop 2).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «tavi-rishba-shabbat-17b» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["ואידך", "אמר"]) ∧
    (((context17bp1.drop 4).take 7 = ["אף", "גידולי", "תרומה", "תרומה", "בו", "ביום", "גזרו"]) ∧ (protectedStatus true false true = true ∧ protectedStatus false false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (original growth : Bool) :
    (inPassage «tavi-rishba-shabbat-17b» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 1 = ["ואידך"]) ∧
    (((context17bp1.drop 4).take 7 = ["אף", "גידולי", "תרומה", "תרומה", "בו", "ביום", "גזרו"]) ∧ (protectedStatus true original growth ≠ protectedStatus false original growth ↔ original = false ∧ growth = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases original <;> cases growth <;> decide

end Talmud.TaviAddsTerumaGrowth
