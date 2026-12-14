import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 14a:16. Rabbi Zeira applies a strict three-handbreadth residual gap after disregarding the curved section.
MODEL: Track end coordinates in integral handbreadths on one axis, holding the remaining sections otherwise qualified.
-/
namespace Talmud.CurvedBeamGapRule
open Catalog

def test (v : Person) (l r : Nat) := v=«rav-zera» ∧ (l≤r ∧ r<l+3)

theorem criterion (l r k : Nat) (q : test «rav-zera» l r) :
    ¬test «rav-zera» l (r+k) ↔ 3-(r-l)≤k := by
  simp [test] at * <;> grind

theorem boundary (l r k : Nat) (q : l≤r) :
    test «rav-zera» l (r-k) ↔ k≤r-l ∧ r-l≤k+2 ∨ l=0 ∧ r≤k := by
  simp [test] at * <;> grind

end Talmud.CurvedBeamGapRule
