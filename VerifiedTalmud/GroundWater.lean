import VerifiedTalmud.Catalog

namespace Talmud.GroundWater
open Catalog

/- SOURCE: Berakhot 22b:9–10.
MODELING: Compare the broad and ground-only readings of Judah’s forty seah. Drawn water is allowed in the ground in the offered resolution. -/

def broad (p : Person) (volume : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 40≤volume

def narrow (p : Person) (volume : Nat) (vessel : Prop) := p=«rabbi-yehudah-b-ilai» ∧ 40≤volume ∧ ¬vessel

theorem vesselDifference (volume : Nat) (vessel : Prop) : broad «rabbi-yehudah-b-ilai» volume ∧ ¬narrow «rabbi-yehudah-b-ilai» volume vessel ↔ vessel ∧ volume≥40 := by
  unfold broad narrow at *
  grind

theorem drawnCase (volume : Nat) (vessel : Prop) (drawn : Prop) : drawn → ¬vessel → (drawn ∧ narrow «rabbi-yehudah-b-ilai» volume vessel ↔ broad «rabbi-yehudah-b-ilai» volume) := by
  unfold broad narrow at *
  grind

end Talmud.GroundWater
