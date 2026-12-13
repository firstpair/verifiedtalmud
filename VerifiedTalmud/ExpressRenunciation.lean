import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 26b:14. Abaye answers Pappa that an explicit statement governs despite opposite defaults on the house.
MODEL: Courtyard renounced. The house is addressed explicitly or left unstated.
-/
namespace Talmud.ExpressRenunciation
open Catalog

def house (speaker : Person) (defaultYes : Bool) (words : Option Bool) :=
  if speaker=«abaye» then words.getD defaultYes else defaultYes

theorem diverge (w : Option Bool) :
    house «abaye» true w ≠ house «abaye» false w ↔ w=none := by
  cases w <;> simp [house]

theorem flip (b : Bool) (w : Option Bool) :
    house «abaye» b w ≠ b ↔ w=some (!b) := by
  cases w with
  | none => simp [house]
  | some v => cases b <;> cases v <;> simp [house]

end Talmud.ExpressRenunciation
