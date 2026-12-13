import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 64a:3. Rabbi Eliezer accepts a later development as an opening where foreknowledge would have prevented the vow.
MODEL: Compare the stated new-event opening alone. Do not infer automatic dissolution.
-/
namespace Talmud.NewCircumstance
open Catalog

def test (v : Person) (newFact stillVow : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ newFact ∧ ¬stillVow

theorem failure (n s : Prop) :
    ¬test «rabbi-eliezer-b-hyrcanus» n s ↔ ¬n ∨ s := by
  simp [test] at * <;> grind

theorem alternatives (n a b : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» n a ∨ test «rabbi-eliezer-b-hyrcanus» n b) ↔ test «rabbi-eliezer-b-hyrcanus» n (a ∧ b) := by
  simp [test] at * <;> grind

end Talmud.NewCircumstance
