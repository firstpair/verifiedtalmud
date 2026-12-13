import VerifiedTalmud.Catalog

namespace Talmud.TitheOrigins
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:5:3.
MODELING: The classification concerns biblical status. A separating test must distinguish the two sources of impurity while location is fixed, as required by the objections. No unique ruling is inferred from a biblical source. -/

def biblical (p : Person) (primary : Prop) :=
  (p = «bar-kappara» ∧ primary) ∨ p = «rabbi-yochanan-b-napacha»
def separates (p : Person) :=
  ∃ f : Prop → Prop, ∀ primary, f (biblical p primary) ↔ primary

theorem disagreement (x : Prop) :
    (biblical «rabbi-yochanan-b-napacha» x ∧ ¬ biblical «bar-kappara» x) ↔ ¬x := by
  have h : «bar-kappara» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [biblical,h]

theorem retained : separates «bar-kappara» := by
  have h : «bar-kappara» ≠ «rabbi-yochanan-b-napacha» := by decide
  exact ⟨id, by simp [biblical,h]⟩

theorem obstruction : ¬separates «rabbi-yochanan-b-napacha» := by
  rintro ⟨f,h⟩
  have a := (h True).mpr trivial
  have b := h False
  simp [biblical] at a b
  contradiction

end Talmud.TitheOrigins
