import VerifiedTalmud.Catalog

namespace Talmud.ExclusiveClasses
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:9:1–2.
MODELING: Meir’s two categories have a single transition before adulthood. Use abstract ordered boundaries for beginning of fine eligibility and adulthood. No calendar conversion. -/

def fine (p : Person) (age : Nat) (boundary : Nat) (adult : Nat) := p=«rabbi-meir» ∧ (boundary≤age ∧ age<adult)

theorem criterion (age : Nat) (boundary : Nat) (adult : Nat) (h : age<adult) : fine «rabbi-meir» age boundary adult ↔ ¬(age<boundary) := by
  unfold fine at *
  grind

theorem consequence (age : Nat) (boundary : Nat) (adult : Nat) (h : boundary<adult) : fine «rabbi-meir» age boundary adult ∧ ¬fine «rabbi-meir» (age+1) boundary adult ↔ age+1=adult := by
  unfold fine at *
  grind

end Talmud.ExclusiveClasses
