import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 86b:11. Rav Huna gives three for entry and one for continued service.
MODEL: Hold Rabba’s ordinary time and waiter awareness fixed. Count those still present after a single group starts.
-/
namespace Talmud.TableService
open Catalog

def test (v : Person) (arrived gone : Nat) := v=«rav-huna» ∧ 3≤arrived ∧ gone<arrived

theorem history (a b : Nat) :
    (test «rav-huna» a b ∧ ¬test «rav-huna» (a-b) 0) ↔ 3≤a ∧ (a=b+1 ∨ a=b+2) := by
  simp [test] at * <;> omega

theorem last (a b : Nat) (h : test «rav-huna» a b) :
    ¬test «rav-huna» a (b+1) ↔ a=b+1 := by
  simp [test] at * <;> omega

end Talmud.TableService
