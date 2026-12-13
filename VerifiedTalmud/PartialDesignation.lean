import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 50a:6-8. Abaye challenges Rabba with excess tithing. The response invokes fractional grain designation.
MODEL: Model the English two-tenths example using a total of ten equal lots. Allow equal division of each selected unit into halves.
-/
namespace Talmud.PartialDesignation
open Catalog

def selection (v : Person) (lot selected assigned : Nat) :=
  v=«abaye» ∧ selected=2*lot ∧ 2*assigned=selected

theorem exact (n s a : Nat) (h : selection «abaye» n s a) :
    10*a=10*n ∧ 10*n-s=8*a ∧ s-a=a := by
  unfold selection at h; omega

theorem uniform (n s a : Nat) (h : selection «abaye» n s a) (k : 0<n) :
    ¬∃ m : Nat, s*m=a := by
  rintro ⟨m,e⟩; unfold selection at h; by_cases p:m=0
  · simp [p] at e; omega
  · have l:=Nat.mul_le_mul_left s (show 1≤m by omega); omega

end Talmud.PartialDesignation
