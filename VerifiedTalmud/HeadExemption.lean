import VerifiedTalmud.Catalog

namespace Talmud.HeadExemption
open Catalog
set_option autoImplicit false

def scope (p : Person) (a b c : Prop) := p=«shmuel-(amora)» ∧ ¬a ∧ ¬b ∧ c

theorem separate (a b c : Prop) (x : scope «shmuel-(amora)» a b c) : c ∧ (a ↔ b) ∧ ¬(a ↔ c) := by
  unfold scope at *
  grind

theorem independent (c : Prop) : scope «shmuel-(amora)» False False c ∧ ¬scope «shmuel-(amora)» True True c ↔ c := by
  unfold scope at *
  grind

end Talmud.HeadExemption
