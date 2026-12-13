import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 32b:4-6. Abba Shaul uses a peruta of value while the first authority invokes an olive-bulk.
MODEL: Restrict to inadvertent eating of eligible teruma. Normalize quantity and value to separate integral scales with positive cutoffs q and p. Compare liability for principal with its fifth.
-/
namespace Talmud.TerumaMeasureDivergence
open Catalog

def test (v : Person) (u : Prop) (x y q p : Nat) := v=«abba-shaul» ∧ (0<q ∧ 0<p ∧ ((u ∧ p≤y) ∨ (¬u ∧ q≤x)))

theorem criterion (x y q p : Nat) (a : 0<q) (b : 0<p) :
    test «abba-shaul» True x y q p ∧ ¬test «abba-shaul» False x y q p ↔ x<q ∧ p≤y := by
  simp [test] at * <;> grind

theorem boundary (x y p q k : Nat) (h : test «abba-shaul» False x y q p) :
    test «abba-shaul» True x (y+k) q p ↔ p-y≤k := by
  simp [test] at * <;> omega

end Talmud.TerumaMeasureDivergence
