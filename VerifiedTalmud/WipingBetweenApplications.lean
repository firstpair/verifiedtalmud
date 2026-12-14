import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 93b:13-14. Abaye’s objection from completion is answered by distinguishing a hand from a finger, and he identifies the bowl rim.
MODEL: Assume exactly one prescribed action at each stage. Flags mark completion, wiping the whole hand and wiping the finger on the rim respectively.
-/
namespace Talmud.WipingBetweenApplications
open Catalog

def test (v : Person) (c h r : Prop) := v=«abaye» ∧ (((h ↔ c) ∧ (r ↔ ¬c)))

theorem criterion (c h r : Prop) (q : test «abaye» c h r) :
    (¬h ↔ r) ∧ (h ∨ r) := by
  simp [test] at * <;> grind

theorem boundary (c h r : Prop) (q : test «abaye» c h r) :
    test «abaye» (¬c) r h ∧ ¬test «abaye» (¬c) h r := by
  simp [test] at * <;> grind

end Talmud.WipingBetweenApplications
