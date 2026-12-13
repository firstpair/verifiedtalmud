import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 106a:14. Rava cites a contrast between confession before witnesses and confession after them.
MODEL: Measure principal as four units of the outward fifth so the augmented total has five units. Compare only monetary parts, omitting the common offering. Exclude simultaneous events.
-/
namespace Talmud.BaileeConfessionAmounts
open Catalog

def test (v : Person) (c w t p : Nat) := v=«rava» ∧ (0<p ∧ ((c<w ∧ t=5*p) ∨ (w<c ∧ t=8*p)))

theorem criterion (c w t p : Nat) (h : test «rava» c w t p) :
    (t<8*p ↔ c<w) ∧ (5*p<t ↔ w<c) := by
  simp [test] at * <;> grind

theorem boundary (c w t p x : Nat) (h : test «rava» c w t p) (q : test «rava» w c x p) :
    t+x=13*p ∧ (t-x)+(x-t)=3*p := by
  simp [test] at * <;> omega

end Talmud.BaileeConfessionAmounts
