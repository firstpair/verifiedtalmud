import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 102b:2-4. Rabbi and Rabbi Elazar son of Rabbi Shimon differ over a whole live bird below the ordinary measure.
MODEL: Compare the proposed limb route with the ordinary measure. A positive subthreshold quantity is covered on the second reconstruction only when the live classification applies. This does not infer a minimum for meat alone.
-/
namespace Talmud.LimbArgumentLimit
open Catalog

def test (v : Person) (l : Prop) (q u : Nat) := 0<q ∧ 0<u ∧ (v=«rabi» ∧ u≤q ∨ v=«rabbi-elazar-b-shimon» ∧ (l ∨ u≤q))

theorem criterion (l : Prop) (q u : Nat) :
    test «rabbi-elazar-b-shimon» l q u ∧ ¬test «rabi» l q u ↔ l ∧ 0<q ∧ q<u := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (l : Prop) (q u k : Nat) (h : test «rabbi-elazar-b-shimon» l q u) :
    test «rabi» l (q+k) u ↔ u-q≤k := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.LimbArgumentLimit
