import VerifiedTalmud.Catalog

namespace Talmud.SidepostScale
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:6:1–2.
MODELING: Model width alone for sideposts away from the wall with the other requirements met. Each handbreadth has a positive number of ticks. Near the wall Yose concedes. No ruling at a contested spacing boundary. -/

def wide (p : Option Person) (near : Prop) (ticks width : Nat) :=
  0 < width ∧ (p=none ∨ near ∨ 3*ticks ≤ width)

theorem disagreement (n w : Nat) (near : Prop) :
    (wide none near n w ∧ ¬wide (some «rabbi-yose-b-chalafta») near n w) ↔
      ¬near ∧ 0<w ∧ w<3*n := by
  simp [wide]
  grind

theorem repair (n w k : Nat) (hn : 0<n) :
    wide (some «rabbi-yose-b-chalafta») False n (w+k) ↔ 3*n-w ≤ k := by
  simp [wide]
  omega

theorem scale (n w : Nat) (b : Prop) :
    wide (some «rabbi-yose-b-chalafta») b (2*n) (2*w) ↔
    wide (some «rabbi-yose-b-chalafta») b n w := by
  by_cases h : b <;> simp [wide,h] <;> omega

end Talmud.SidepostScale
