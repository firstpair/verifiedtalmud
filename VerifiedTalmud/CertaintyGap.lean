import VerifiedTalmud.Catalog
/-! 85b:3–6. Formalization of Rava’s assessment of the reach of arguments for saving life. Scope is restricted to the arguments as compared in this passage. Do not infer a prohibition from a gap in a proof. -/
namespace Talmud.CertaintyGap
open Catalog

def establishes (p : Person) (certain : Prop) :=
  p = «shmuel-(amora)» ∨ ((p = «rabbi-akiva» ∨ p = «rabbi-yishmael-b-elisha» ∨ p = «rabbi-shimon-b-menasya») ∧ certain)
theorem collect (c : Prop) : (∃ p, p ≠ «shmuel-(amora)» ∧ establishes p c) ↔ c := by
  constructor
  · rintro ⟨p,ne,h⟩; exact (h.resolve_left ne).2
  · intro h; exact ⟨«rabbi-akiva»,by decide,.inr ⟨.inl rfl,h⟩⟩
theorem unanswered (p : Person) : (∀ c, establishes p c) ↔ p = «shmuel-(amora)» := by
  exact ⟨fun h => (h False).elim id (fun u => u.2.elim),fun e _ => .inl e⟩
theorem contrast (c : Prop) :
    (establishes «shmuel-(amora)» c ∧ ¬establishes «rabbi-yishmael-b-elisha» c ∧ ¬establishes «rabbi-akiva» c) ↔ ¬c := by
  simp [establishes,show «rabbi-yishmael-b-elisha» ≠ «shmuel-(amora)» by decide,show «rabbi-akiva» ≠ «shmuel-(amora)» by decide]

end Talmud.CertaintyGap
