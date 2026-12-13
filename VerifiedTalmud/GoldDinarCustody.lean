import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 62a:3. Rava distinguishes direct damage to a gold dinar from negligent custody accepted on a silver valuation.
MODEL: For one coin let g exceed s. Direct damage uses actual value, negligent loss the represented value. No other loss categories are included.
-/
namespace Talmud.GoldDinarCustody
open Catalog

def test (v : Person) (d : Prop) (g s p : Nat) := v=«rava» ∧ (s<g ∧ ((d ∧ p=g) ∨ (¬d ∧ p=s)))

theorem criterion (d : Prop) (g s p : Nat) (q : test «rava» d g s p) :
    (s<p ↔ d) ∧ (p<g ↔ ¬d) := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (g s p x : Nat) (q : test «rava» d g s p) (h : test «rava» (¬d) g s x) :
    p+x=g+s ∧ (p-x)+(x-p)=g-s := by
  by_cases j : d <;> simp [test,j] at * <;> omega

end Talmud.GoldDinarCustody
