import VerifiedTalmud.Catalog

namespace Talmud.TreeExemptionScope
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 1:1:5.
MODELING: Meir's exception list is shared across two classifications. Separate eligibility for an intentional exemption from the actual exercise of intent. -/

def barren (p : Person) (olive : Prop) (fig : Prop) := p=«rabbi-meir» ∧ ¬(olive ∨ fig)

def exempt (p : Person) (olive : Prop) (fig : Prop) (intent : Prop) := p=«rabbi-meir» ∧ intent ∧ ¬olive ∧ ¬fig

theorem classificationWithoutExemption (olive : Prop) (fig : Prop) (intent : Prop) : barren «rabbi-meir» olive fig ∧ ¬exempt «rabbi-meir» olive fig intent ↔ ¬olive ∧ ¬fig ∧ ¬intent := by
  unfold barren exempt at *
  grind

theorem irrelevanceOfIntent (olive : Prop) (fig : Prop) : (exempt «rabbi-meir» olive fig True ↔ exempt «rabbi-meir» olive fig False) ↔ olive ∨ fig := by
  unfold exempt at *
  grind

end Talmud.TreeExemptionScope
