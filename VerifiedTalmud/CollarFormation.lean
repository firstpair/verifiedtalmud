import VerifiedTalmud.Catalog

namespace Talmud.CollarFormation
open Catalog
set_option autoImplicit false

def formation (p : Person) (n u : Prop) := p=«rav» ∧ n ∧ u

theorem compare (n u : Prop) : u ∧ ¬formation «rav» n u ↔ u ∧ ¬n := by
  unfold formation at *
  grind

theorem separate (n u : Prop) (h : formation «rav» n u) : n ∧ ¬formation «rav» (¬n) u ∧ ¬formation «rav» n (¬u) := by
  unfold formation at *
  grind

end Talmud.CollarFormation
