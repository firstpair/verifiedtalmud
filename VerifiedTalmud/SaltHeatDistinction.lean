import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 97b:4-6. The objection distinguishes Shmuel’s comparison for salting from his explicit cooking analogy for pickling.
MODEL: Model the proposed contrast of heat with cooking. In this comparison cooked entails a blanket restriction, roasted does not. Model a lexical contrast as an additional premise, not a logical necessity of ordinary language.
-/
namespace Talmud.SaltHeatDistinction
open Catalog

def test (v : Person) (c p b : Prop) := v=«shmuel-(amora)» ∧ (p ∧ (c → ¬p) ∧ (b ↔ c))

theorem criterion (c p b : Prop) (q : test «shmuel-(amora)» c p b) :
    ¬b ∧ ¬c ∧ ¬test «shmuel-(amora)» True p b := by
  simp [test] at * <;> grind

theorem boundary (p b : Prop) :
    (∃ c : Prop, test «shmuel-(amora)» c p b) ↔ p ∧ ¬b := by
  constructor
  · rintro ⟨c,h⟩
    simp [test] at h
    grind
  · intro h
    exact ⟨False, by simp [test] <;> grind⟩

end Talmud.SaltHeatDistinction
