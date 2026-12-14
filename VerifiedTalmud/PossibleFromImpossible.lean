import VerifiedTalmud.Catalog

namespace Talmud.PossibleFromImpossible
open Catalog
set_option autoImplicit false

def analogy (p : Person) (g e a : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((g → ¬a) ∧ e ∧ (e → a))

theorem rejection (g e a : Prop) (x : analogy «rabbi-eliezer-b-hyrcanus» g e a) : ¬g ∧ a := by
  unfold analogy at *
  grind

theorem limit : ¬(∀ g e a : Prop, ¬g → analogy «rabbi-eliezer-b-hyrcanus» g e a) := by
 intro h
 have t := h False False False (by simp)
 simp [analogy] at t

end Talmud.PossibleFromImpossible
