import VerifiedTalmud.Catalog
/-! 33b:1. Food: 0 sacred, 1 teruma, 2 non-sacred, 3 second tithe. He defiles sacred food and disqualifies teruma. The view is attributed by abbreviation to Rabbi Meir, left unlinked. They remain permitted to him. -/
namespace Talmud.RabbinicImmersionAndTeruma
open Catalog

def words : List String := ["כל", "הטעון", "ביאת", "מים", "מדברי", "סופרים", "מטמא", "את", "הקדש", "ופוסל", "את", "התרומה", "ומותר", "בחולין", "ובמעשר", "דברי", "ר\"מ"]

abbrev disqualified (food : Nat) : Bool := food ≤ 1

theorem textualCase  :
    ((words.drop 6).take 6 = ["מטמא", "את", "הקדש", "ופוסל", "את", "התרומה"]) ∧
    (disqualified 0 = true ∧ disqualified 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 3 = ["ומותר", "בחולין", "ובמעשר"]) ∧
    (disqualified 2 = false ∧ disqualified 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbinicImmersionAndTeruma
