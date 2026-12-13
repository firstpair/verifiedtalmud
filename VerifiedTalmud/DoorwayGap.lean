import VerifiedTalmud.Catalog
/-! 11b:12. DISPUTE upright reeds and a crosspiece already above them. MODELING two nonnegative gaps. -/
namespace Talmud.DoorwayGap
open Catalog

def passes (p : Person) (left right : Nat) := p = «rav-nachman-b-yaakov» ∨ (left = 0 ∧ right = 0)

theorem total (l r : Nat) : passes «rav-sheshet» l r ↔ l + r = 0 := by
  have h : «rav-sheshet» ≠ «rav-nachman-b-yaakov» := by decide
  simp [passes,h]

theorem disagree (l r : Nat) : passes «rav-nachman-b-yaakov» l r ∧ ¬ passes «rav-sheshet» l r ↔ 0 < max l r := by
  rw [total]
  simp [passes]
  omega

theorem partialContact (n : Nat) (h : n > 0) : passes «rav-nachman-b-yaakov» 0 n ∧ ¬ passes «rav-sheshet» 0 n := by
  rw [disagree]
  omega

end Talmud.DoorwayGap
