import VerifiedTalmud.Catalog

namespace Talmud.EarlierIsrael
open Catalog

/- SOURCE: Chullin 101b:8–9.
MODELING: Use Rava’s earlier occurrence of Israel and the answer placing it after the incident. No dating of the law is assumed. -/

def objection (p : Person) (useDate : Nat) (sinai : Nat) := p=rava ∧ useDate<sinai

def answer (incident : Nat) (useDate : Nat) := incident<useDate

theorem twoIntervals (incident : Nat) (useDate : Nat) (sinai : Nat) : objection rava useDate sinai → answer incident useDate → incident+2≤sinai := by
  unfold objection answer at *
  grind

theorem logicalLimit (incident : Nat) (sinai : Nat) : (∃ d : Nat, objection rava d sinai ∧ answer incident d) ↔ incident+2≤sinai := by
  unfold objection answer
  constructor
  · rintro ⟨d,h⟩; grind
  · intro h; exact ⟨incident+1, by grind⟩

end Talmud.EarlierIsrael
