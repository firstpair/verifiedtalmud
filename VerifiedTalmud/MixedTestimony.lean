import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 165b:3-6. Rabbi Yirmeya inclines to combine one written and one oral testimony.
MODEL: Generalize as an arithmetic count of independent pairs for the same loan with no witness reused. Do not count claims or payments.
-/
namespace Talmud.MixedTestimony
open Catalog

def test (v : Person) (written oral pairs : Nat) := v=«rabbi-yirmeyah» ∧ pairs≤written ∧ pairs≤oral

theorem ceiling (w o k : Nat) :
    (test «rabbi-yirmeyah» w o k ∧ ¬test «rabbi-yirmeyah» w o (k+1)) ↔ k=min w o := by
  simp [test] at * <;> omega

theorem gain (w o k : Nat) (h : test «rabbi-yirmeyah» w o k) (p : ¬test «rabbi-yirmeyah» w o (k+1)) :
    test «rabbi-yirmeyah» (w+1) o (k+1) ↔ w<o := by
  simp [test] at * <;> omega

end Talmud.MixedTestimony
