import VerifiedTalmud.Catalog

namespace Talmud.GizzardEvidence
open Catalog
set_option autoImplicit false

def precedent (p : Person) (i h : Prop) := p=«shmuel-(amora)» ∧ (¬i ∧ h)

theorem late (i h : Prop) (x : precedent «shmuel-(amora)» i h) : ¬(¬i → ¬h) ∧ ¬(i ↔ h) := by
  unfold precedent at *
  grind

theorem doubt (i c : Prop) (a : ¬i) (k : c) : precedent «shmuel-(amora)» i True ∧ ¬precedent «shmuel-(amora)» i False ∧ ¬(c → precedent «shmuel-(amora)» i False) := by
  unfold precedent at *
  grind

end Talmud.GizzardEvidence
