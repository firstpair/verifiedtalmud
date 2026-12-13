import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 6b:5-7. A proposed defense of Rav distinguishes an intact handful from one requiring outside flour.
MODEL: Model the contested replenishment explanation before the textual objection. Quantities use a common unit and available outside flour is a bound, not necessarily all used.
-/
namespace Talmud.HandfulRepairDeficit
open Catalog

def test (v : Person) (b : Prop) (n r s : Nat) := v=«rav» ∧ (r≤n ∧ (r=n ∨ b ∧ n≤r+s))

theorem criterion (n r s : Nat) :
    test «rav» True n r s ∧ ¬test «rav» False n r s ↔ r<n ∧ n-r≤s := by
  simp [test] at * <;> grind

theorem boundary (n r : Nat) (h : r<n) :
    test «rav» True n r (n-r) ∧ ¬test «rav» True n r (n-r-1) := by
  simp [test] at * <;> grind

end Talmud.HandfulRepairDeficit
