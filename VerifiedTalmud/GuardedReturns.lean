import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 31a:12-14. Rava interprets repeated return and Rabbi Elazar distinguishes lost property from other returns regarding owner knowledge.
MODEL: Require a protected destination and compare only the notification condition.
-/
namespace Talmud.GuardedReturns
open Catalog

def test (v : Person) (lost secure informed : Prop) := v=«rabbi-elazar-b-pedat» ∧ secure ∧ (lost ∨ informed)

theorem difference (s i : Prop) :
    (test «rabbi-elazar-b-pedat» True s i ∧ ¬test «rabbi-elazar-b-pedat» False s i) ↔ s ∧ ¬i := by
  simp [test] at * <;> grind

theorem repeated (a b i j : Prop) :
    (test «rabbi-elazar-b-pedat» True a i ∧ test «rabbi-elazar-b-pedat» True b j) ↔ test «rabbi-elazar-b-pedat» True (a ∧ b) False := by
  simp [test] at * <;> grind

end Talmud.GuardedReturns
