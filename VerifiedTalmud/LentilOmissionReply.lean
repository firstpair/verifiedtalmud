import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 103a:11-15. Rava explains the inference from naming barley while Rabbi Yohanan proposes a rhetorical alternative on his interlocutor’s premises.
MODEL: Fix omission of lentils and compare proposed explanations. On Rava’s account barley allows error while lentils do not. On Rabbi Yohanan’s counterreading the initial undertaking can bind even after retraction, explaining why the easier case might be left implicit. This is not his own lentil ruling.
-/
namespace Talmud.LentilOmissionReply
open Catalog

def test (v : Person) (b e l : Prop) := v=«rava» ∧ b ∧ ¬e ∧ ¬l ∨ v=«rabbi-yochanan-b-napacha» ∧ b ∧ l

theorem criterion (b e l : Prop) (q : test «rava» b e l) :
    ¬test «rabbi-yochanan-b-napacha» b e l ∧ test «rabbi-yochanan-b-napacha» b e (¬l) := by
  simp [test,«rava»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (b e l : Prop) (q : b) :
    ¬test «rava» b e l ∧ ¬test «rabbi-yochanan-b-napacha» b e l ↔ e ∧ ¬l := by
  simp [test,«rava»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.LentilOmissionReply
