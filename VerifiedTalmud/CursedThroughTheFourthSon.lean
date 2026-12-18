import VerifiedTalmud.Catalog
/-! 70a:20. Views: 0 castrated, 1 sodomized. It is asked; both happened. -/
namespace Talmud.CursedThroughTheFourthSon
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "סרסו", "משום", "הכי", "קללו", "ברביעי", "אלא", "למ\"ד", "רבעו", "מאי", "שנא", "רביעי", "נלטייה", "בהדיא", "הא", "והא", "הואי"]

abbrev explained2557 (view : Nat) : Bool := view == 0

theorem textualCase  :
    ((words.drop 0).take 7 = ["בשלמא", "למ\"ד", "סרסו", "משום", "הכי", "קללו", "ברביעי"]) ∧
    (explained2557 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["אלא", "למ\"ד", "רבעו", "מאי", "שנא", "רביעי"]) ∧
    (explained2557 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CursedThroughTheFourthSon
