import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 14a:5. The account after the heavenly voice invokes Rabbi Yehoshua’s rejection of its authority.
MODEL: Test whether an already selected practice survives either the voice alone or another independent obstacle. No claim which school actually practiced.
-/
namespace Talmud.VoiceAndPractice
open Catalog

def test (v : Person) (p o : Prop) := v=«rabbi-yehoshua-b-hananyah» ∧ (p ∧ ¬o)

theorem criterion (p o : Prop) :
    test «rabbi-yehoshua-b-hananyah» p o ∧ ¬test «rabbi-yehoshua-b-hananyah» p True ↔ p ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (p o a : Prop) :
    test «rabbi-yehoshua-b-hananyah» p (o ∨ a) ↔ test «rabbi-yehoshua-b-hananyah» p o ∧ test «rabbi-yehoshua-b-hananyah» p a := by
  simp [test] at * <;> grind

end Talmud.VoiceAndPractice
