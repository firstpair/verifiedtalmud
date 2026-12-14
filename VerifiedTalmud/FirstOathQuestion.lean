import VerifiedTalmud.Catalog

namespace Talmud.FirstOathQuestion
open Catalog
set_option autoImplicit false

def test (p : Person) (d w c l : Prop) := p=«rabbi-yirmeyah» ∧ (c ∧ ¬d ∧ (l ↔ c ∧ (d ∨ w)))

theorem equivalent (d w c l : Prop) (x : test «rabbi-yirmeyah» d w c l) : (l ↔ w) ∧ ((l → d) ↔ ¬w) := by
  unfold test at *
  grind

theorem underdetermined (d c : Prop) (x : c ∧ ¬d) : test «rabbi-yirmeyah» d True c True ∧ test «rabbi-yirmeyah» d False c False ∧ ¬(test «rabbi-yirmeyah» d False c True) := by
  unfold test at *
  grind

end Talmud.FirstOathQuestion
