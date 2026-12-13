import VerifiedTalmud.Catalog

namespace Talmud.AltarPriority
open Catalog

/- SOURCE: Yoma 33a:2–4.
MODELING: Use the first five stages of Abaye’s order in accordance with Abba Saul. Abstract integer positions allow interposed work. Lamps here means tending the first five. -/

def altarPriority (p : Person) (large : Nat) (incenseWood : Nat) (logs : Nat) (ashes : Nat) (lamps : Nat) := p=abaye ∧ (large<incenseWood ∧ incenseWood<logs ∧ logs<ashes ∧ ashes<lamps)

theorem criterion (large : Nat) (incenseWood : Nat) (logs : Nat) (ashes : Nat) (lamps : Nat) (h : altarPriority abaye large incenseWood logs ashes lamps) : large+4≤lamps := by
  unfold altarPriority at *
  grind

theorem consequence (large : Nat) (incenseWood : Nat) (logs : Nat) (ashes : Nat) (lamps : Nat) (h : altarPriority abaye large incenseWood logs ashes lamps) (b : lamps=large+4) : incenseWood=large+1 ∧ logs=large+2 ∧ ashes=large+3 := by
  unfold altarPriority at *
  grind

end Talmud.AltarPriority
