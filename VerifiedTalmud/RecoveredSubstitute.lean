import VerifiedTalmud.Catalog

namespace Talmud.RecoveredSubstitute
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 9:6:1.
MODELING: Joshua reports both outcomes for a substitute. Akiva conditions direct use on the order of recovery and the relevant service. Count strict order only, leaving simultaneous events open. Deferred realization through sale is distinct from direct use. -/

def direct (p : Person) (recovered service : Nat) :=
  p=Person.akiva ∧ service<recovered
def contrast (p : Person) (a b : Prop) :=
  p=«rabbi-yehoshua-b-hananyah» ∧ ((a ∧ ¬b) ∨ (b ∧ ¬a))

theorem straddle (a b s : Nat) (ha : a≠s) (hb : b≠s) :
    contrast «rabbi-yehoshua-b-hananyah» (direct Person.akiva a s) (direct Person.akiva b s) ↔
    min a b < s ∧ s < max a b := by
  simp [contrast,direct]
  omega

theorem possible (a b : Nat) :
    (∃ s, a<s ∧ s<b ∧ contrast «rabbi-yehoshua-b-hananyah» (direct Person.akiva a s)
      (direct Person.akiva b s)) ↔ a+1<b := by
  constructor
  · rintro ⟨s,h,k,_⟩
    omega
  · intro h
    exact ⟨a+1,by simp [contrast,direct,h]⟩

theorem shift (a s k : Nat) :
    direct Person.akiva (a+k) (s+k) ↔ direct Person.akiva a s := by
  simp [direct]

end Talmud.RecoveredSubstitute
