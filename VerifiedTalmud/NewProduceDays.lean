import VerifiedTalmud.Catalog

namespace Talmud.NewProduceDays
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:3.
MODELING: Compare Aha’s thirty days with the local period of mashing. Take endpoints inclusively on a one-based calendar. -/

def fixed (day : Nat) := day≤30

def ordinary (day : Nat) (custom : Nat) := day≤custom

theorem shortCustom (day : Nat) (custom : Nat) : fixed day → ¬ordinary day custom → custom<30 := by
  unfold fixed ordinary at *
  grind

theorem everyDate (custom : Nat) : (∀ d, fixed d ↔ ordinary d custom) ↔ custom=30 := by
  unfold fixed ordinary
  constructor
  · intro h; have a := h 30; have b := h custom; grind
  · grind

end Talmud.NewProduceDays
