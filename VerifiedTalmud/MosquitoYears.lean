import VerifiedTalmud.Catalog

namespace Talmud.MosquitoYears
open Catalog

/- SOURCE: Chullin 58b:2–3.
MODELING: Model Abaye’s reply to Pappa about proverbial years as a change of units. Assume positive integer ticks per proverbial year. No biological claim is made. -/

def consistent (p : Person) (year day : Nat) := p=abaye ∧ 0<year ∧ 7*year<day

theorem bound (y d : Nat) (h : y>0) : consistent abaye y d ↔ y≤(d-1)/7 := by
  simp [consistent,h]; omega

theorem existsUnit (d : Nat) : (∃ y, consistent abaye y d) ↔ d≥8 := by
  constructor
  · unfold consistent; grind
  · intro h; exact ⟨1,by unfold consistent; grind⟩

end Talmud.MosquitoYears
