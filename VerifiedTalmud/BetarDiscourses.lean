import VerifiedTalmud.Catalog

namespace Talmud.BetarDiscourses
open Catalog
set_option autoImplicit false

def discourses (p : Person) (r j : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (r=24 ∧ j=60)

theorem proportion (r j : Nat) (x : discourses «rabbi-yochanan-b-napacha» r j) : 2*j=5*r ∧ j-r=36 := by
  unfold discourses at *
  grind

theorem overlap (r j k : Nat) (x : discourses «rabbi-yochanan-b-napacha» r j) (y : k≤r) : j-k≥36 ∧ (j-k=36 ↔ k=r) := by
  unfold discourses at *
  grind

end Talmud.BetarDiscourses
