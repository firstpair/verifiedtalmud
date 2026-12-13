import VerifiedTalmud.Catalog

namespace Talmud.FestivalLoafDates
open Catalog

/- SOURCE: Pesachim 47a:5.
MODELING: Use Mari's ordinary baking date and the extra advance when the eve of the festival is Sabbath. Count baking and consumption days inclusively and ignore other impediments. -/

def dates (p : Person) (baked : Nat) (festival : Nat) (inclusive : Nat) (sabbathEve : Prop) := p=«rav-mari» ∧ ((sabbathEve ∧ baked+2=festival) ∨ (¬sabbathEve ∧ baked+1=festival)) ∧ inclusive=festival-baked+1

theorem rangeAndDiagnostic (baked : Nat) (festival : Nat) (inclusive : Nat) (sabbathEve : Prop) : dates «rav-mari» baked festival inclusive sabbathEve → 2≤inclusive ∧ inclusive≤3 ∧ (inclusive=3 ↔ sabbathEve) := by
  unfold dates at *
  grind

theorem onedayAdjustment (baked : Nat) (festival : Nat) (inclusive : Nat) : dates «rav-mari» baked festival inclusive False → ∀ b n : Nat, dates «rav-mari» b festival n True → b+1=baked ∧ inclusive+1=n := by
  unfold dates at *
  grind

end Talmud.FestivalLoafDates
