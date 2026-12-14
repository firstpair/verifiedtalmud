import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 43a:14-17. Rav Pappa confines substantive review to requests after the first two.
MODEL: Number requests starting at one. Model return for a first or second request and thereafter only on substance.
-/
namespace Talmud.RepeatedAcquittalPlea
open Catalog

def test (v : Person) (s : Prop) (n : Nat) := v=«rav-pappa» ∧ (0<n ∧ (n≤2 ∨ s))

theorem criterion (n : Nat) :
    test «rav-pappa» True n ∧ ¬test «rav-pappa» False n ↔ 3≤n := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) (h : test «rav-pappa» False n) :
    ¬test «rav-pappa» False (n+1) ↔ n=2 := by
  simp [test] at * <;> grind

end Talmud.RepeatedAcquittalPlea
