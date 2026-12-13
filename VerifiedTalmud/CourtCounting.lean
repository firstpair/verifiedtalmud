import VerifiedTalmud.Catalog

namespace Talmud.CourtCounting
open Catalog
set_option autoImplicit false

def count (p : Person) (w f d : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((w ∨ f) ∧ (w → ¬d) ∧ (f → d))

theorem derivation (w f d : Prop) (x : count «rabbi-eliezer-b-hyrcanus» w f d) (y : d) : f ∧ ¬w := by
  unfold count at *
  grind

theorem exclude (w f d : Prop) (x : count «rabbi-eliezer-b-hyrcanus» w f d) : (w ↔ ¬f) ∧ (f ↔ d) := by
  unfold count at *
  grind

end Talmud.CourtCounting
