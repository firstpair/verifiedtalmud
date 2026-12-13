import VerifiedTalmud.Catalog

namespace Talmud.SurvivalPresumption
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 3:4:1.
MODELING: In the Mishnah use Eleazar ben Parta as written. The next paragraph gives a different personal name. Restrict the model to the contrast between a ship in difficulty and a ship already lost. The dual restrictions require eligibility on both possible statuses. -/

def eat (p : Person) (lost aliveCase deathCase : Prop) :=
  p = «rabbi-elazar-b-parta» ∧ aliveCase ∧ (lost → deathCase)

theorem change (a d : Prop) :
    (eat «rabbi-elazar-b-parta» False a d ∧ ¬ eat «rabbi-elazar-b-parta» True a d)
    ↔ a ∧ ¬d := by
  simp [eat]
  <;> grind

theorem opposite (l : Prop) :
    (¬eat «rabbi-elazar-b-parta» l True False ∧
      ¬eat «rabbi-elazar-b-parta» l False True) ↔ l := by
  simp [eat]

theorem persistence (a d : Prop) :
    (∀ l, eat «rabbi-elazar-b-parta» l a d) ↔ a ∧ d := by
  constructor
  · intro h
    exact ⟨(h True).2.1,(h True).2.2 trivial⟩
  · exact fun h _ => ⟨rfl,h.1,fun _ => h.2⟩

end Talmud.SurvivalPresumption
