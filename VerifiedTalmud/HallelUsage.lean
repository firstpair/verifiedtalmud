import VerifiedTalmud.Catalog

namespace Talmud.HallelUsage
open Catalog
set_option autoImplicit false

def reading (p : Person) (d l : Prop) := p=«rabbi-yose-b-chalafta» ∧ (d ∧ ¬l)

theorem resolve (d l : Prop) (x : reading «rabbi-yose-b-chalafta» d l) : ¬(d → l) ∧ ¬(d ↔ l) := by
  unfold reading at *
  grind

theorem uniqueness (d l m : Prop) (x : reading «rabbi-yose-b-chalafta» d l) (a : d → l ∨ m) : m ∧ ¬l := by
  unfold reading at *
  grind

end Talmud.HallelUsage
