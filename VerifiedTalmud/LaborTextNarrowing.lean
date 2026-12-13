import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 99b:2. Rabbi Elazar narrows labor first to speech and then to Torah instead of conversation.
MODEL: Model the two exclusions separately. Let f and s mark use of the first and second proofs and let o and t identify the oral and Torah branches. Torah study in this comparison is oral.
-/
namespace Talmud.LaborTextNarrowing
open Catalog

def test (v : Person) (f s o t : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((t → o) ∧ (f → o) ∧ (s → o → t))

theorem criterion (f s : Prop) :
    (∀ o : Prop, ¬test «rabbi-elazar-b-pedat» f s o False) ↔ f ∧ s := by
  constructor
  · intro h
    have a := h True
    have b := h False
    simp [test] at a b
    grind
  · intro h o q
    simp [test] at q
    grind

theorem boundary (f s o t : Prop) (h : test «rabbi-elazar-b-pedat» f s o t) (q : ¬t) :
    (o → ¬s) ∧ (¬o → ¬f) ∧ ¬(f ∧ s) := by
  simp [test] at * <;> grind

end Talmud.LaborTextNarrowing
