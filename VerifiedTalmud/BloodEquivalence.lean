import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 59b:3-4. Rabbi Yoḥanan compares blood before atonement to blood afterward. The Gemara tests reversing the argument.
MODEL: Track misuse liability at the two stages and distinguish the equality premise from its endpoint anchor.
-/
namespace Talmud.BloodEquivalence
open Catalog

def test (v : Person) (before after : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (before ↔ after)

theorem anchor (b a : Prop) :
    (test «rabbi-yochanan-b-napacha» b a ∧ ¬a) ↔ ¬b ∧ ¬a := by
  simp [test] at * <;> grind

theorem symmetry (b a : Prop) :
    test «rabbi-yochanan-b-napacha» b a ↔ test «rabbi-yochanan-b-napacha» (¬b) (¬a) := by
  simp [test] at * <;> grind

end Talmud.BloodEquivalence
