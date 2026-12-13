import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 49b:15-18. Abaye preserves the reversal of egg and olive thresholds between return and zimmun.
MODEL: Use ordered symbolic volumes and the positions as stated before Rabbi Yoḥanan’s emendation.
-/
namespace Talmud.ReversedMeasures
open Catalog

def test (v : Person) (z : Prop) (olive egg amount : Nat) := ((v=«rabbi-meir» ↔ z) ∧ olive≤amount) ∨ (¬(v=«rabbi-meir» ↔ z) ∧ egg≤amount)

theorem exchange (z : Prop) (o e a : Nat) :
    test «rabbi-meir» z o e a ↔ test «rabbi-yehudah-b-ilai» (¬z) o e a := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem interval (o e a : Nat) :
    (test «rabbi-meir» True o e a ∧ ¬test «rabbi-meir» False o e a) ↔ o≤a ∧ a<e := by
  simp [test] at * <;> grind

end Talmud.ReversedMeasures
