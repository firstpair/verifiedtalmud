import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 79b:1-3. Rav Huna son of Rav Yehoshua reads the reduction as loss of the legal status of ten.
MODEL: Assume a ten-handbreadth room with heights measured in tenths. The strict gap below three fails also at equality, despite English saying less than seven.
-/
namespace Talmud.HayReduction
open Catalog

def wall (v : Person) (hay : Nat) :=
  v=«rav-huna-b-r-yehoshua» ∧ hay≤100 ∧ 100-hay<30

theorem withdrawal (h d : Nat) (w : wall «rav-huna-b-r-yehoshua» h) :
    ¬ wall «rav-huna-b-r-yehoshua» (h-d) ↔ d≥h-70 := by
  simp [wall] at *; omega

theorem firstLoss (h d : Nat) (k : wall «rav-huna-b-r-yehoshua» (h-d)) (w : ¬wall «rav-huna-b-r-yehoshua» (h-(d+1))) :
    h=71+d := by
  simp [wall] at *; omega

end Talmud.HayReduction
