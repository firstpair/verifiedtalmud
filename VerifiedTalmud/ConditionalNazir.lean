import VerifiedTalmud.Catalog
/-! 4:6:3–5. Evaluate the son’s fallback as a conditional undertaking. Assume capacity to undertake the second vow when invoked. This answers the question posed to Rabban Shimon ben Gamliel without settling the age boundary or identifying the later speaker. -/
namespace Talmud.ConditionalNazir
open Catalog

def reply (examiner : Person) (father valid : Prop) :=
  examiner = «rabban-shimon-b-gamliel-(ii)» ∧ (father ∨ (¬father ∧ valid))
theorem reduce (f v : Prop) : reply «rabban-shimon-b-gamliel-(ii)» f v ↔ f ∨ v := by
  classical
  by_cases h : f <;> simp [reply,h]
theorem robust (v : Prop) : (∀ f, reply «rabban-shimon-b-gamliel-(ii)» f v) ↔ v := by
  simp [reduce]; exact ⟨fun h => (h False).resolve_left id,fun h _ => .inr h⟩
theorem distinct (f v : Prop) (h : reply «rabban-shimon-b-gamliel-(ii)» f v) : (¬f ↔ (¬f ∧ v)) := by
  rw [reduce] at h; grind

end Talmud.ConditionalNazir
