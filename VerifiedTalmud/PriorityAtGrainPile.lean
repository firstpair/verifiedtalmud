import VerifiedTalmud.Catalog

namespace Talmud.PriorityAtGrainPile
open Catalog
set_option autoImplicit false

def liable (p : Person) (g t : Nat) := p=«abaye» ∧ (g≤t)

theorem before (g t u : Nat) (x : ¬liable «abaye» g t) (k : u≤t) : ¬liable «abaye» g u ∧ u<g := by
  unfold liable at *
  grind

theorem switch (g t u : Nat) (x : ¬liable «abaye» g t) (y : liable «abaye» g u) : t<u ∧ t<g ∧ g≤u := by
  unfold liable at *
  grind

end Talmud.PriorityAtGrainPile
