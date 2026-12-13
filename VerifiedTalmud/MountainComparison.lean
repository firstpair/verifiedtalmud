import VerifiedTalmud.Catalog

namespace Talmud.MountainComparison
open Catalog
set_option autoImplicit false

def distinction (p : Person) (u l b : Prop) := p=«rabbi-shimon-b-lakish» ∧ (u ∧ (b → ¬l))

theorem counter (u l b : Prop) (x : distinction «rabbi-shimon-b-lakish» u l b) (h : l) : u ∧ ¬b := by
  unfold distinction at *
  grind

theorem mountain (b l : Prop) (x : distinction «rabbi-shimon-b-lakish» True True b) : distinction «rabbi-shimon-b-lakish» True l b ∧ ¬ distinction «rabbi-shimon-b-lakish» False l b := by
  unfold distinction at *
  grind

end Talmud.MountainComparison
