import VerifiedTalmud.Catalog
/-! 12b:15–18. Test the explanation for the date 21 Nisan with the conventional 29 or 30 day month as a hypothesis. Count endpoints inclusively. Contrast counting touched months and their majorities with counting complete months. -/
namespace Talmud.ConcealmentMonths
open Catalog

def spans (p : Person) (leap : Bool) (a n : Nat) :=
  p = «moses» ∧ (a = 29 ∨ a = 30) ∧ (n = 29 ∨ n = 30) ∧
    2*(a-6) > a ∧ 2*21 > n ∧ (if leap then 3 else 2 : Nat) = 3
theorem extra (a n : Nat) (x : a = 29 ∨ a = 30) (y : n = 29 ∨ n = 30) (b : Bool) :
    spans «moses» b a n ↔ b = true := by
  cases b <;> simp [spans] <;> omega
theorem incomplete (a n : Nat) (h : spans «moses» true a n) (middle : Nat) :
    a-6+middle+21 < a+middle+n := by
  have := h.2; omega
theorem bounds (a n m : Nat) (h : spans «moses» true a n) (u : m = 29 ∨ m = 30) :
    73 ≤ a-6+m+21 ∧ a-6+m+21 ≤ 75 := by
  have := h.2; omega

end Talmud.ConcealmentMonths
