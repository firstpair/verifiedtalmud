import VerifiedTalmud.Catalog

namespace Talmud.VineyardPremium
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 7:4:1–3.
MODELING: Huna and Sheshet dispute the denominator of a third in the dispossessed vineyard case. Keep the attribution open. Test one requested increment against the alternative bases without fixing what the total wage includes. -/

def both (a b : Person) (wages value premium : Nat) :=
 ((a=«rav-huna» ∧ b=«rav-sheshet») ∨ (a=«rav-sheshet» ∧ b=«rav-huna»)) ∧ 3*premium≤wages ∧ 3*premium≤value

theorem bound (w v x : Nat) : both «rav-huna» «rav-sheshet» w v x ↔ x≤min w v / 3 := by
  simp [both, Nat.min_def]; split <;> omega

theorem edge (w v : Nat) (h : w<v) : ¬both «rav-huna» «rav-sheshet» w v (w/3+1) ∧ 3*(w/3+1)≤v ↔ w/3<v/3 := by
  rw [bound]; simp [Nat.le_of_lt h]; omega

end Talmud.VineyardPremium
