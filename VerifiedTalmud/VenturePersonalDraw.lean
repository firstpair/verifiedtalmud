import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 104b:14-15. Rava limits even the loan half of the joint venture to business use.
MODEL: Partition capital n equally into a loan l and deposit d. Compare the proposed permission to spend x from the loan with Rava’s restriction on personal use.
-/
namespace Talmud.VenturePersonalDraw
open Catalog

def test (v : Person) (r : Prop) (n l d x : Nat) := v=«rava» ∧ (l=d ∧ n=l+d ∧ x≤l ∧ (r → x=0))

theorem criterion (n l d x : Nat) (q : test «rava» False n l d x) :
    2*x≤n ∧ (¬test «rava» True n l d x ↔ 0<x) := by
  simp [test] at * <;> grind

theorem boundary (n l d x : Nat) (q : test «rava» False n l d x) :
    n-x=d+(l-x) ∧ (n-x=d ↔ x=l) := by
  simp [test] at * <;> grind

end Talmud.VenturePersonalDraw
