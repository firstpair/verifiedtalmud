import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 21a:16. The teaching gives priority to Sodom salt and supplies an alternative when unavailable.
MODEL: For an offering needing a positive quantity model selection between the two named supplies. Quantities represent available stock, not a prescribed minimum. Do not compare other varieties.
-/
namespace Talmud.SaltSupplyFallback
open Catalog

def test (s : Prop) (a b : Nat) := s ∧ 0<a ∨ ¬s ∧ a=0 ∧ 0<b

theorem criterion (a b : Nat) :
    (test True a b ∨ test False a b) ↔ 0<a+b := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (a b : Nat) (_h : test s a b) :
    test s (a+1) b ↔ s := by
  simp [test] at * <;> grind

end Talmud.SaltSupplyFallback
