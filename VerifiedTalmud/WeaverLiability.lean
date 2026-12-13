import VerifiedTalmud.Catalog

namespace Talmud.WeaverLiability
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 10:5:2.
MODELING: Count independent beam incidents of the disputed kind alongside uncontested individual acts. Preserve the two opposing attributions. -/

def exempt (p : Person) (solo : Nat) (total : Nat) := p=rabi ∧ total=solo

def liable (p : Person) (beams : Nat) (solo : Nat) (total : Nat) := p=«rabbi-elazar-b-shimon» ∧ total=solo+beams

theorem coincidence (beams : Nat) (solo : Nat) (total : Nat) : exempt rabi solo total ∧ liable «rabbi-elazar-b-shimon» beams solo total ↔ beams=0 ∧ total=solo := by
  unfold exempt liable at *
  grind

theorem majoritySource (beams : Nat) (solo : Nat) (total : Nat) : liable «rabbi-elazar-b-shimon» beams solo total → (2*beams>total ↔ solo<beams) := by
  unfold liable at *
  grind

end Talmud.WeaverLiability
