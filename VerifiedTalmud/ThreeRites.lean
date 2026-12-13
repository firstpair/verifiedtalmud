import VerifiedTalmud.Catalog

namespace Talmud.ThreeRites
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:10:5.
MODELING: Tanhum reports a distinction between three acts in one lapse and separately counted categories. Model only the two counts in the text. -/

def threeRites (p : Person) (grouped : Prop) (count : Nat) := p=«rebbi-tanhum-b-yudan» ∧ ((grouped ∧ count=1) ∨ (¬grouped ∧ count=3))

theorem criterion (grouped : Prop) (count : Nat) (n : Nat) (h : threeRites «rebbi-tanhum-b-yudan» grouped count) (k : threeRites «rebbi-tanhum-b-yudan» (¬grouped) n) (g : grouped) : n=count+2 := by
  unfold threeRites at *
  grind

theorem consequence (grouped : Prop) (count : Nat) (h : threeRites «rebbi-tanhum-b-yudan» grouped count) : count<3 ↔ grouped := by
  unfold threeRites at *
  grind

end Talmud.ThreeRites
