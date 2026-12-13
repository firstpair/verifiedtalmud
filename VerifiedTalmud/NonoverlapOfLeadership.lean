import VerifiedTalmud.Catalog

namespace Talmud.NonoverlapOfLeadership
open Catalog

/- SOURCE: Berakhot 48b:8–9.
MODELING: Read Rabbi Yohanan's explanation of the extended conversation as requiring no overlap between successive tenures. Model the conversation as delaying a planned succession by whole ticks. Adjacent tenures are allowed. We do not infer an exact duration. -/

def ordered (p : Person) (oldEnd : Nat) (planned : Nat) (delay : Nat) := p=«rabbi-yochanan-b-napacha» ∧ oldEnd≤planned+delay

theorem delayThreshold (oldEnd : Nat) (planned : Nat) (delay : Nat) : ordered «rabbi-yochanan-b-napacha» oldEnd planned delay ↔ oldEnd-planned≤delay := by
  unfold ordered at *
  grind

theorem minimumPositiveDelay (oldEnd : Nat) (planned : Nat) (delay : Nat) : 0<delay → ordered «rabbi-yochanan-b-napacha» oldEnd planned delay → ¬ordered «rabbi-yochanan-b-napacha» oldEnd planned (delay-1) → planned+delay=oldEnd := by
  unfold ordered at *
  grind

end Talmud.NonoverlapOfLeadership
