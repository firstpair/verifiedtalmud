import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 2:1:4. Judah’s three for the oven and one for the stove are used in the concluding comparison.
MODEL: Apply the passage’s two-sided extension to independent upper and lower clearances in handbreadths.
-/
namespace Talmud.OvenInsulation
open Catalog

def sufficient (v : Person) (oven : Bool) (a b : Nat) :=
  v=«rabbi-yehudah-b-ilai» ∧ (if oven then 3 else 1) ≤ min a b

theorem difference (a b : Nat) :
    (sufficient «rabbi-yehudah-b-ilai» false a b ∧ ¬sufficient «rabbi-yehudah-b-ilai» true a b) ↔
    min a b=1 ∨ min a b=2 := by
  simp [sufficient]; omega

theorem improvement (a b k : Nat) :
    sufficient «rabbi-yehudah-b-ilai» true (a+k) (b+k) ↔ 3-min a b≤k := by
  simp [sufficient]; omega

end Talmud.OvenInsulation
