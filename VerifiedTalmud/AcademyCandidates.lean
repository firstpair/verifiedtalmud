import VerifiedTalmud.Catalog
/-! SOURCE Berakhot 27b:21–22. MODELING Limit the comparison to three proposals and the two objections actually raised, independent of whether the chosen scholar accepts office. -/
namespace Talmud.AcademyCandidates
open Catalog

def considered (p : Person) := p = «rabbi-yehoshua-b-hananyah» ∨ p = «rabbi-akiva» ∨ p = «rabbi-elazar-b-azaryah»
def survives (p : Person) (party ancestry : Prop) :=
  considered p ∧ ¬(party ∧ p = «rabbi-yehoshua-b-hananyah») ∧ ¬(ancestry ∧ p = «rabbi-akiva»)
theorem select (p : Person) : survives p True True ↔ p = «rabbi-elazar-b-azaryah» := by
  have d : «rabbi-elazar-b-azaryah» ≠ «rabbi-yehoshua-b-hananyah» ∧ «rabbi-elazar-b-azaryah» ≠ «rabbi-akiva» := by decide
  simp only [survives,considered,true_and]
  grind
theorem eliminate (a b : Prop) : (¬survives «rabbi-yehoshua-b-hananyah» a b ∧ ¬survives «rabbi-akiva» a b) ↔ a ∧ b := by
  simp [survives,considered,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» by decide,show «rabbi-akiva» ≠ «rabbi-yehoshua-b-hananyah» by decide]
theorem needed (a b : Prop) :
    (∀ x, survives x a b → x = «rabbi-elazar-b-azaryah») ↔ a ∧ b := by
  constructor
  · intro h
    exact (eliminate a b).mp ⟨fun y => (by decide : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-elazar-b-azaryah») (h _ y),
      fun k => (by decide : «rabbi-akiva» ≠ «rabbi-elazar-b-azaryah») (h _ k)⟩
  · rintro ⟨ha,hb⟩ x hx
    exact (select x).mp (by simpa [ha,hb] using hx)

end Talmud.AcademyCandidates
