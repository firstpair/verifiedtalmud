import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 107a:3. Shmuel gives three exceptions to the inference from exemption to a residual prohibition.
MODEL: Count distinct categories within his inventory. Assume the three exceptions are distinct and repeated acts do not add categories.
-/
namespace Talmud.ExceptionInventory
open Catalog

def test (v : Person) (categories permitted : Nat) := v=«shmuel-(amora)» ∧ permitted≤3 ∧ permitted≤categories

theorem guaranteed (n p : Nat) (h : test «shmuel-(amora)» n p) (k : 3<n) :
    0<n-p ∧ n-3≤n-p := by
  simp [test] at * <;> omega

theorem majority (n : Nat) :
    (∃ p, test «shmuel-(amora)» n p ∧ n-p<p) ↔ 1≤n ∧ n<6 := by
  constructor
  · rintro ⟨p,h,k⟩; unfold test at h; omega
  · intro k; exact ⟨min n 3,by simp [test]; omega⟩

end Talmud.ExceptionInventory
