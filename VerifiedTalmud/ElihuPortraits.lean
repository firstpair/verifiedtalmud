import VerifiedTalmud.Catalog

namespace Talmud.ElihuPortraits
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 5:6:3.
MODELING: Akiva identifies Elihu with Balaam. Elazar ben Azarya argues by cases before proposing Isaac. Use distinct identifications, without asserting historical identity. -/

def akiva (p : Person) (balaam : Prop) := p=Person.akiva ∧ balaam

def reply (p : Person) (balaam : Prop) (concealed : Prop) (challenge : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (balaam → concealed) ∧ (¬balaam → challenge)

theorem exhaustiveObjection (balaam : Prop) (concealed : Prop) (challenge : Prop) : reply «rabbi-elazar-b-azaryah» balaam concealed challenge → concealed ∨ challenge := by
  unfold reply at *
  grind

theorem rivalIdentification (balaam : Prop) (concealed : Prop) (challenge : Prop) (isaac : Prop) : reply «rabbi-elazar-b-azaryah» balaam concealed challenge → isaac → (isaac → ¬balaam) → challenge ∧ ¬akiva Person.akiva balaam := by
  unfold akiva reply at *
  grind

end Talmud.ElihuPortraits
