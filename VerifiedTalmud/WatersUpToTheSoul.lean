import VerifiedTalmud.Catalog
/-! 37a:4. Waters to the soul. Do not sweep me. -/
namespace Talmud.WatersUpToTheSoul
open Catalog

def words : List String := ["ועליו", "מפרש", "בקבלה", "(תהלים", "סט,", "ב)", "הושיעני", "אלהים", "כי", "באו", "מים", "עד", "נפש", "טבעתי", "ביון", "מצולה", "ואין", "מעמד", "וגו'", "(תהלים", "סט,", "טז)", "אל", "תשטפני", "שבולת", "מים", "ואל", "תבלעני", "מצולה", "וגו'"]

abbrev saved4233 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 7 = ["הושיעני", "אלהים", "כי", "באו", "מים", "עד", "נפש"]) ∧
    (saved4233 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["אל", "תשטפני", "שבולת", "מים"]) ∧
    (saved4233 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WatersUpToTheSoul
