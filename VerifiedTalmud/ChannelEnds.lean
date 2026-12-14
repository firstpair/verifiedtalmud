import VerifiedTalmud.Catalog

namespace Talmud.ChannelEnds
open Catalog

/- SOURCE: Eruvin 87a:9–11.
MODELING: For a channel requiring separation assume an overhead wall that if present spans both ends. The small Avel channel need not settle the dispute. -/

def bothEnds (entry : Nat) (exitHeight : Nat) := 10≤entry ∧ 10≤exitHeight

def judah (p : Person) (entry : Nat) (exitHeight : Nat) (overhead : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (overhead ∨ (10≤entry ∧ 10≤exitHeight))

theorem wallDependence (entry : Nat) (exitHeight : Nat) (overhead : Prop) : judah «rabbi-yehudah-b-ilai» entry exitHeight overhead ∧ ¬bothEnds entry exitHeight ↔ overhead ∧ (entry<10 ∨ exitHeight<10) := by
  unfold bothEnds judah at *
  grind

theorem unilateralRepair (entry : Nat) (exitHeight : Nat) (overhead : Prop) : ¬overhead → exitHeight<10 → ∀ n : Nat, ¬judah «rabbi-yehudah-b-ilai» (entry+n) exitHeight overhead := by
  unfold judah at *
  grind

end Talmud.ChannelEnds
