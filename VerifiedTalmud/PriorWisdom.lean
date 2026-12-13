import VerifiedTalmud.Catalog

namespace Talmud.PriorWisdom
open Catalog

/- SOURCE: Berakhot 55a:14.
MODELING: Apply Rabbi Yohanan's prerequisite twice. Between grants suppose existing wisdom is retained and the first grant is the only possible new source of wisdom. This is a conditional iteration of the saying. -/

def first (p : Person) (initial : Prop) (firstGrant : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (firstGrant → initial)

def second (p : Person) (initial : Prop) (firstGrant : Prop) (secondGrant : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (secondGrant → initial ∨ firstGrant)

theorem noBootstrap (initial : Prop) (firstGrant : Prop) (secondGrant : Prop) : first «rabbi-yochanan-b-napacha» initial firstGrant → second «rabbi-yochanan-b-napacha» initial firstGrant secondGrant → secondGrant → initial := by
  unfold first second at *
  grind

theorem roomLeftByTheTeaching (initial : Prop) : first «rabbi-yochanan-b-napacha» initial False ∧ second «rabbi-yochanan-b-napacha» initial False False ∧ ((∀ a b : Prop, first «rabbi-yochanan-b-napacha» initial a ∧ second «rabbi-yochanan-b-napacha» initial a b) ↔ initial) := by
  unfold first second
  refine ⟨by grind,by grind,?_⟩
  constructor
  · intro h
    have := h True False
    grind
  · grind

end Talmud.PriorWisdom
