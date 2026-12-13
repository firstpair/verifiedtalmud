import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 144a:2. Rava treats Rav Safra’s investment as undertaken for his own benefit even without an express declaration.
MODEL: Represent the ruling by removing the whole gain from a common profit pool, leaving principal untouched. Assume no losses and separate a declaration from the accepted study-based inference.
-/
namespace Talmud.SafraProfitAllocation
open Catalog

def test (v w : Person) (d s : Prop) (g p c : Nat) := v=«rava» ∧ w=«rav-safra» ∧ ((d ∨ s) ∧ p+c=g ∧ c=0)

theorem criterion (s : Prop) (g p c : Nat) (h : test «rava» «rav-safra» False s g p c) :
    p=g ∧ s ∧ (0<g → c<p) := by
  simp [test,«rava»,«rav-safra»] at * <;> grind

theorem boundary (d s : Prop) (g p c : Nat) (h : test «rava» «rav-safra» d s g p c) :
    test «rava» «rav-safra» d False g p c ↔ d ∧ p=g := by
  simp [test,«rava»,«rav-safra»] at * <;> grind

end Talmud.SafraProfitAllocation
