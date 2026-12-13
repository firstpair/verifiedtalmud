import VerifiedTalmud.Catalog

namespace Talmud.VineyardGapReduction
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 1:1:11.
MODELING: For the incident recounted by Yohanan use whole cubits and the reported strict reduction below ten. Do not resolve the permissibility of exactly ten. -/

def repair (p : Person) (width : Nat) (fill : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 10<width ∧ fill≤width ∧ width-fill<10

theorem leastMaterial (width : Nat) (fill : Nat) : repair «rabbi-yochanan-b-napacha» width fill → 2≤fill ∧ width-10+1≤fill := by
  unfold repair at *
  grind

theorem attainability (width : Nat) : 10<width → repair «rabbi-yochanan-b-napacha» width (width-10+1) ∧ ¬repair «rabbi-yochanan-b-napacha» width (width-10) := by
  unfold repair at *
  grind

end Talmud.VineyardGapReduction
