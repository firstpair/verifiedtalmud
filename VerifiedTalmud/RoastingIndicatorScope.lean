import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 112a:9-10. Rav Ashi challenges the indicator transmitted in Rav Pappa’s name.
MODEL: Use elapsed time and possible unequal completion times. Test a hypothetical signal at completion of the lower side against readiness of both. This is a logical counterexample only.
-/
namespace Talmud.RoastingIndicatorScope
open Catalog

def test (v : Person) (l u t : Nat) := (v=«rav-pappa» ∧ l≤t) ∨ (v=«rav-ashi» ∧ l≤t ∧ u≤t)

theorem criterion (l u t : Nat) :
    test «rav-pappa» l u t ∧ ¬test «rav-ashi» l u t ↔ l≤t ∧ t<u := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

theorem boundary (l u : Nat) :
    (∀ t : Nat, test «rav-pappa» l u t → test «rav-ashi» l u t) ↔ u≤l := by
  constructor
  · intro h
    have z := h l
    simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind
  · simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

end Talmud.RoastingIndicatorScope
