import VerifiedTalmud.Catalog
/-! 112a:1–2. Vegetables: 0 radish, 1 cucumber, 2 turnip stalks. Permitted. -/
namespace Talmud.CucumberAndRadish
open Catalog

def paragraph1 : List String := ["דאגב", "חורפיה", "בלע", "אבל", "קישות", "גריר", "לבי", "פסקיה", "ואכיל"]
def paragraph2 : List String := ["קילחי", "דליפתא", "שרי", "דסילקא", "אסירי", "ואי", "פתך", "בהו", "דליפתא", "שפיר", "דמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev scrape2607 (vegetable : Nat) : Bool := vegetable != 0

theorem textualCase  :
    ((words.drop 0).take 9 = ["דאגב", "חורפיה", "בלע", "אבל", "קישות", "גריר", "לבי", "פסקיה", "ואכיל"]) ∧
    (scrape2607 0 = false ∧ scrape2607 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["קילחי", "דליפתא", "שרי"]) ∧
    (scrape2607 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CucumberAndRadish
