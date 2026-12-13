import VerifiedTalmud.Catalog

namespace Talmud.RoofSale
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 4:1:1.
MODELING: Consider the roof alone and whole handbreadths. Treat ten as inclusive. Look only at the two exclusions stated in this paragraph, assuming the sale otherwise includes this roof. -/

def excluded (p : Person) (height : Nat) (door : Prop) :=
  10 ≤ height ∨ (p = «rabbi-yehudah-b-ilai» ∧ door)

theorem additional (h : Nat) (d : Prop) :
    (excluded «rabbi-yehudah-b-ilai» h d ∧ ¬10 ≤ h) ↔ d ∧ h < 10 := by
  unfold excluded
  grind

theorem simultaneous (h k : Nat) (d : Prop) :
    (excluded «rabbi-yehudah-b-ilai» h d ↔ excluded «rabbi-yehudah-b-ilai» (h+k) False)
    ↔ 10 ≤ h ∨ (d ↔ 10-h ≤ k) := by
  unfold excluded
  grind

theorem lower (h k : Nat) (d : Prop) :
    (excluded «rabbi-yehudah-b-ilai» h d ∧ ¬ excluded «rabbi-yehudah-b-ilai» (h-k) d)
    ↔ ¬d ∧ 10 ≤ h ∧ h-10 < k := by
  unfold excluded
  grind

end Talmud.RoofSale
