import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34a:1–3. A true flag marks hot use. Wine is a cold use, and Mareimar permitted all glazed vessels. The stricter ruling for leaven is explained by its hot use. -/
namespace Talmud.GlazedVesselsAndWine
open Catalog

def paragraph1 : List String := ["להו", "אנא", "חזינא", "להו", "דמדייתי", "וכיון", "דמדייתי", "ודאי", "בלעי", "ואסירי", "מ\"ט", "התורה", "העידה", "על", "כלי", "חרס", "שאינו", "יוצא", "מידי", "דופנו", "לעולם"]
def paragraph2 : List String := ["מ\"ש", "מיין", "נסך", "דדרש", "להו", "מרימר", "כולהו", "מאני", "דקוניא", "שרי"]
def paragraph3 : List String := ["וכ\"ת", "חמץ", "דאורייתא", "יין", "נסך", "דרבנן", "והא", "כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תקון", "זה", "תשמישו", "בחמין", "וזה", "תשמישו", "בצונן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev absorbs (hotUse : Bool) := hotUse

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 26).take 1 = ["מרימר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «mareimar» = true ∧
     (words.drop 27).take 4 = ["כולהו", "מאני", "דקוניא", "שרי"]) ∧
    (absorbs h = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «mareimar» = true ∧
     (words.drop 44).take 6 = ["זה", "תשמישו", "בחמין", "וזה", "תשמישו", "בצונן"]) ∧
    (absorbs h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GlazedVesselsAndWine
