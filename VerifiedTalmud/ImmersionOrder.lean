import VerifiedTalmud.Catalog

namespace Talmud.ImmersionOrder
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 3:1:1.
MODELING: Represent two described sequences, with one occurrence of each relevant act in discrete slots. The heave procedure is an allowed alternative, not a requirement that tying always precede immersion. -/

def sancta (untie : Nat) (dip : Nat) (tie : Nat) := untie<dip ∧ dip<tie

def alternative (dip : Nat) (tie : Nat) := tie<dip

theorem incompatibleSequences (untie : Nat) (dip : Nat) (tie : Nat) : sancta untie dip tie → ¬alternative dip tie ∧ untie+2≤tie := by
  unfold sancta alternative at *
  grind

theorem whenASlotExists (untie : Nat) (tie : Nat) : (∃ d : Nat, sancta untie d tie) ↔ untie+2≤tie := by
  unfold sancta
  constructor
  · rintro ⟨d,hd⟩
    omega
  · intro h
    exact ⟨untie+1, by omega⟩

end Talmud.ImmersionOrder
