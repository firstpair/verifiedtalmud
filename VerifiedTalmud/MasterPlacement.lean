import VerifiedTalmud.Catalog

namespace Talmud.MasterPlacement
open Catalog

/- SOURCE: Gittin 40a:5–6.
MODELING: Joshua ben Levi’s initial formulation and Rabba bar Sheila’s narrowed evidence, with physical placement implying presence. -/

def broad (p : Person) (present : Prop) := p=«rabbi-yehoshua-b-levi» ∧ present

def narrow (p : Person) (places : Prop) := p=«rabba-bar-sheila» ∧ places

theorem objectionIsolated (present : Prop) (places : Prop) : broad «rabbi-yehoshua-b-levi» present ∧ ¬narrow «rabba-bar-sheila» places ↔ present ∧ ¬places := by
  unfold broad narrow at *
  grind

theorem scopeContainment (present : Prop) (places : Prop) : (places → present) → narrow «rabba-bar-sheila» places → broad «rabbi-yehoshua-b-levi» present := by
  unfold broad narrow at *
  grind

end Talmud.MasterPlacement
