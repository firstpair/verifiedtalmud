import VerifiedTalmud.Catalog

namespace Talmud.AbsorbentDistinctions
open Catalog

/- SOURCE: Niddah 3b:2–3.
MODELING: Restrict to the proposed cloth examples separating the two explanations. Treat a tightly placed cloth as a special case. -/

def ordinary (p : Person) (cloth : Prop) := p=abaye ∧ cloth

def narrow (p : Person) (cloth : Prop) (tight : Prop) := p=rava ∧ cloth ∧ tight

theorem pointOfSeparation (cloth : Prop) (tight : Prop) : ¬(ordinary abaye cloth ↔ narrow rava cloth tight) ↔ cloth ∧ ¬tight := by
  unfold ordinary narrow at *
  grind

theorem indeterminatePlacement (cloth : Prop) (tight : Prop) : (ordinary abaye cloth ∨ narrow rava cloth tight) → ((ordinary abaye cloth ∧ narrow rava cloth tight) ↔ tight) := by
  unfold ordinary narrow at *
  grind

end Talmud.AbsorbentDistinctions
