import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 6:4:1-2. Rabbi Yohanan treats the two objects alike in the exemption case, in contrast with the earlier distinction.
MODEL: Compare sender liability in a human court for the specified intermediary. Record the contrast as a rival reading, leaving the ownerless objection open and the identification of Hezekiah unindexed.
-/
namespace Talmud.SenderCivilDistinction
open Catalog

def test (v : Person) (s e f : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (((s ∧ ¬e) ∨ ¬s ∧ (e ↔ f)))

theorem criterion (e f : Prop) :
    test «rabbi-yochanan-b-napacha» True e f ∧ test «rabbi-yochanan-b-napacha» False e f ↔ ¬e ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (e s : Prop) :
    (test «rabbi-yochanan-b-napacha» s e True ↔ test «rabbi-yochanan-b-napacha» s e False) ↔ s := by
  simp [test] at * <;> grind

end Talmud.SenderCivilDistinction
