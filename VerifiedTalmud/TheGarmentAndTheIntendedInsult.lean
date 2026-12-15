import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:4. The action was directed at the garment. Contrast a strict direct-contact test with the proposed purposive reading. Use the stated intention in the exchange between Rav Aḥa of Difti and unnumbered Ravina. Limit the test to these alternatives. -/
namespace Talmud.TheGarmentAndTheIntendedInsult
open Catalog

def words : List String := ["ההוא", "דאמר", "לדביתהו", "קונם", "שאי", "את", "נהנית", "לי", "עד", "שתרוקי", "בו", "ברשב\"ג", "אתת", "ורקק", "אלבושיה", "א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "והא", "האי", "לזילותא", "קא", "מיכוין", "א\"ל", "מירק", "על", "מני", "דרשב\"ג", "זילותא", "רבתא", "היא"]

abbrev fulfills (purpose direct garment : Bool) := direct || (purpose && garment)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 1 = ["ברשב\"ג"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 16).take 3 = ["רב", "אחא", "מדפתי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 8).take 4 = ["עד", "שתרוקי", "בו", "ברשב\"ג"] ∧
     (words.drop 12).take 3 = ["אתת", "ורקק", "אלבושיה"]) ∧
    (fulfills p false true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 16).take 4 = ["רב", "אחא", "מדפתי", "לרבינא"] ∧
     (words.drop 20).take 5 = ["והא", "האי", "לזילותא", "קא", "מיכוין"] ∧
     (words.drop 26).take 7 = ["מירק", "על", "מני", "דרשב\"ג", "זילותא", "רבתא", "היא"]) ∧
    (fulfills true d g ≠ fulfills false d g ↔ d = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

end Talmud.TheGarmentAndTheIntendedInsult
