import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 77a:1. Prior fitness of the red heifer is invoked for food impurity despite present prohibition.
MODEL: Model one earlier interval of fitness with a beginning and an exclusive end. This short unit supplies no named speaker.
-/
namespace Talmud.PriorFitnessBounds
open Catalog

def prior (start finish now : Nat) := ∃ t, start≤t ∧ t<finish ∧ t<now

theorem criterion (s f n : Nat) :
    prior s f n ↔ s<min f n := by
  constructor
  · rintro ⟨t,h,k,l⟩; omega
  · intro h; exact ⟨s,by omega⟩

theorem persistence (s f n k : Nat) (h : prior s f n) :
    prior s f (n+k) := by
  rw [criterion] at *; omega

end Talmud.PriorFitnessBounds
