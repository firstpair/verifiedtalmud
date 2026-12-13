import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 29b:8. Rabbi Shimon ben Elazar restricts price totals alongside the earlier measure restriction.
MODEL: Separate the two speech conditions to compare their content. Assume an ordinary request by item count.
-/
namespace Talmud.MarketSpeech
open Catalog

def test (v : Person) (measure price : Prop) := v=«rabbi-shimon-b-elazar» ∧ ¬price ∧ ¬measure

theorem separate (m p : Prop) :
    (¬m ∧ ¬test «rabbi-shimon-b-elazar» m p) ↔ ¬m ∧ p := by
  simp [test] at * <;> grind

theorem merge (a b c d : Prop) :
    test «rabbi-shimon-b-elazar» (a ∨ c) (b ∨ d) ↔ test «rabbi-shimon-b-elazar» a b ∧ test «rabbi-shimon-b-elazar» c d := by
  simp [test] at * <;> grind

end Talmud.MarketSpeech
