import VerifiedTalmud.Catalog
/-! 111b:19. The preceding case concerns eating it with kutaḥ after contact with a meat knife. The next page explains absorption. For the cucumber alone the continuation permits eating after surface residue is scraped away. -/
namespace Talmud.RadishQualification
open Catalog

def words : List String := ["וה\"מ", "צנון"]

abbrev barred597 (radish scraped : Bool) := radish || !scraped

theorem textualCase  :
    ((words.drop 0).take 2 = ["וה\"מ", "צנון"]) ∧
    (barred597 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 2 = ["וה\"מ", "צנון"]) ∧
    (barred597 false s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RadishQualification
