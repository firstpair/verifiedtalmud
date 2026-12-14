import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 52b:5-7. The two objections to Rabbi Elazar bar Tzadok’s reports explain their proposed order.
MODEL: Evaluate an incident as precedent only when the observer was mature and the court competent. Test what the second incident must add to answer the first objection.
-/
namespace Talmud.ChildhoodTestimonyOrder
open Catalog

def test (m c : Prop) := m ∧ c

theorem criterion (m c : Prop) :
    ¬test m c ∧ test True c ↔ ¬m ∧ c := by
  simp [test] at * <;> grind

theorem boundary (m c : Prop) :
    ¬test True c ∧ ¬test m True ↔ ¬m ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.ChildhoodTestimonyOrder
