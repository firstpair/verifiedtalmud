import VerifiedTalmud.Catalog
/-! 46a:1. Horns are 0 right, 1 left; the flags mark forewarning for each. An ox forewarned for both pays full damage whichever horn it gores with. Only an ox forewarned for one horn keeps an innocuous side: goring with the other horn is not full damage. In an ox entirely forewarned no such side is found. -/
namespace Talmud.ForewarnedOnBothHorns
open Catalog

def words : List String := ["אבל", "מועד", "לגמרי", "לא", "משכחת", "ביה", "צד", "תמות", "כלל:"]

abbrev fullDamage (forewarnedRight forewarnedLeft : Bool) (horn : Nat) : Bool := if horn == 0 then forewarnedRight else forewarnedLeft

theorem textualCase  :
    ((words.drop 0).take 3 = ["אבל", "מועד", "לגמרי"]) ∧
    (fullDamage true true 0 = true ∧ fullDamage true true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["לא", "משכחת", "ביה", "צד", "תמות"]) ∧
    (fullDamage true false 1 = false ∧ fullDamage true false 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForewarnedOnBothHorns
