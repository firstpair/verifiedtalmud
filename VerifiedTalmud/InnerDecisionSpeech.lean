import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 5:1:3. Samuel requires expression of a resolved intention and the donation text supplies the mental counterexample.
MODEL: Separate the oral requirement from the proposed mental rule. No generalization across sacred and ordinary contexts.
-/
namespace Talmud.InnerDecisionSpeech
open Catalog

def test (v : Person) (m l : Prop) := v=«shmuel-(amora)» ∧ (m ∧ l)

theorem criterion (m l : Prop) :
    m ∧ ¬test «shmuel-(amora)» m l ↔ m ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (m l k : Prop) :
    test «shmuel-(amora)» m (l ∨ k) ∧ ¬test «shmuel-(amora)» m l ↔ m ∧ ¬l ∧ k := by
  simp [test] at * <;> grind

end Talmud.InnerDecisionSpeech
