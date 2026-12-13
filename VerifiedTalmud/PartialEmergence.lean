import VerifiedTalmud.Catalog

namespace Talmud.PartialEmergence
open Catalog

/- SOURCE: Beitzah 7a:6.
MODELING: Compare the alternative completion reading with Yohanan's majority threshold implied in the contrast. Use positive integral units and no more than the whole. -/

def full (total : Nat) (outside : Nat) := outside=total

def majority (p : Person) (total : Nat) (outside : Nat) := p=«rabbi-yochanan-b-napacha» ∧ total<2*outside

theorem implicationOnPositiveEggs (total : Nat) (outside : Nat) : 0<total → outside≤total → (full total outside → majority «rabbi-yochanan-b-napacha» total outside) ∧ (majority «rabbi-yochanan-b-napacha» total outside ∧ ¬full total outside → 0<total-outside) := by
  unfold full majority at *
  grind

theorem smallestPossibleSeparation (total : Nat) : (∃ n : Nat, n<total ∧ majority «rabbi-yochanan-b-napacha» total n) ↔ 3≤total := by
  unfold majority
  constructor
  · grind
  · intro h
    exact ⟨total-1,by grind⟩

end Talmud.PartialEmergence
