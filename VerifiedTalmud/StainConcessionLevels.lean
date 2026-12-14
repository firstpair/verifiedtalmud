import VerifiedTalmud.Catalog

namespace Talmud.StainConcessionLevels
open Catalog
set_option autoImplicit false

def challenge (p : Person) (s i t a : Prop) := p=«shmuel-(amora)» ∧ ((t → s) ∧ (i → t ∨ a))

theorem scope (s i t a : Prop) (h : challenge «shmuel-(amora)» s i t a) (k : i) (l : ¬s) : a ∧ ¬t := by
  unfold challenge at *
  grind

theorem conflict (s i t a : Prop) (x : challenge «shmuel-(amora)» s i t a) (k : ¬a) : (i → s) ∧ (¬s → ¬i) := by
  unfold challenge at *
  grind

end Talmud.StainConcessionLevels
