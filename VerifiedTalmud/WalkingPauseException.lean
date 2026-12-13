import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 98a:11-12. Rabbi Yohanan reports that Ben Azzai’s equation of walking with stopping does not apply to throwing.
MODEL: For the intervening domain distinguish an actual pause from a legal pause inferred from walking. Track the exclusion of throwing for sacred writings separately.
-/
namespace Talmud.WalkingPauseException
open Catalog

def test (v w : Person) (p t : Prop) := v=«shimon-b-azzai» ∧ w=«rabbi-yochanan-b-napacha» ∧ (p ∨ ¬t)

theorem criterion (p t : Prop) :
    (¬test «shimon-b-azzai» «rabbi-yochanan-b-napacha» p t ↔ t ∧ ¬p) ∧ (¬t → test «shimon-b-azzai» «rabbi-yochanan-b-napacha» False t) := by
  simp [test,«shimon-b-azzai»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p t : Prop) :
    ((test «shimon-b-azzai» «rabbi-yochanan-b-napacha» p t ↔ p) ∧ test «shimon-b-azzai» «rabbi-yochanan-b-napacha» p t) ↔ p := by
  simp [test,«shimon-b-azzai»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.WalkingPauseException
