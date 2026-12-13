import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 36a:9-11. Rabbi Yehuda’s reasoning about intending to leave portions overnight is tested against acts that do not invalidate the offering itself.
MODEL: Compare the proposed inference from intention and actual disqualification with a broader one based on any prohibited act. A flag selects the broader analogy, which the objections challenge.
-/
namespace Talmud.IntendedActLimitation
open Catalog

def test (v : Person) (i p d b : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (i ∧ (d ∨ b ∧ p))

theorem criterion (i p d : Prop) :
    test «rabbi-yehudah-b-ilai» i p d True ∧ ¬test «rabbi-yehudah-b-ilai» i p d False ↔ i ∧ p ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (p d : Prop) :
    (∀ i : Prop, test «rabbi-yehudah-b-ilai» i p d True ↔ test «rabbi-yehudah-b-ilai» i p d False) ↔ (p → d) := by
  constructor
  · intro h
    have := h True
    simp [test] at * <;> grind
  · simp [test] at * <;> grind

end Talmud.IntendedActLimitation
