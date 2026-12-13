import VerifiedTalmud.Catalog

namespace Talmud.InvisiblePenalty
open Catalog
set_option autoImplicit false

def alternative (p : Person) (i d l : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((l ↔ i ∨ d))

theorem contrast (i a b : Prop) (h : alternative «rav-nahman-b-yitzhak» i True a) (k : alternative «rav-nahman-b-yitzhak» i False b) : (a ∧ ¬b) ↔ ¬i := by
  unfold alternative at *
  grind

theorem recovery (i d l : Prop) (h : alternative «rav-nahman-b-yitzhak» i d l) (x : ¬i) : d ↔ l := by
  unfold alternative at *
  grind

end Talmud.InvisiblePenalty
