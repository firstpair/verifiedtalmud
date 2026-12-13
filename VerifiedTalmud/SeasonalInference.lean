import VerifiedTalmud.Catalog

namespace Talmud.SeasonalInference
open Catalog
set_option autoImplicit false

def narrow (p : Person) (w r c : Prop) := p=«shmuel-(amora)» ∧ ((c → w ∧ r))

theorem summer (w r : Prop) (x : ¬w) (y : ¬r) : ¬narrow «shmuel-(amora)» w r True ∧ ¬(w ∨ r) := by
  unfold narrow at *
  grind

theorem split (w r c : Prop) (x : c) : ¬narrow «shmuel-(amora)» w r c ↔ ¬w ∨ ¬r := by
  unfold narrow at *
  grind

end Talmud.SeasonalInference
