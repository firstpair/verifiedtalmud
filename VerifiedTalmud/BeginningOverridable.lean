import VerifiedTalmud.Catalog
/-! 46b:1. The flag says whether impurity. Not. -/
namespace Talmud.BeginningOverridable
open Catalog

def words : List String := ["טומאה", "דתחילתו", "בר", "מידחא", "טומאה", "הוא", "סופו", "נמי", "דחי", "שבת", "דתחילתו", "לאו", "בר", "מידחא", "שבת", "הוא", "סופו", "נמי", "לא", "דחי"]

abbrev overrides5385 (impurity : Bool) : Bool := impurity

theorem textualCase  :
    ((words.drop 0).take 9 = ["טומאה", "דתחילתו", "בר", "מידחא", "טומאה", "הוא", "סופו", "נמי", "דחי"]) ∧
    (overrides5385 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["שבת", "הוא", "סופו", "נמי", "לא", "דחי"]) ∧
    (overrides5385 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeginningOverridable
