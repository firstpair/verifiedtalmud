import VerifiedTalmud.Catalog

namespace Talmud.QuarterLogChallenge
open Catalog
set_option autoImplicit false

def qualification (p : Person) (a q : Nat) (w s : Prop) := p=«rav-nachman-b-yaakov» ∧ (0<q ∧ q≤a ∧ (w ↔ a=q) ∧ (s ↔ a=q))

theorem uniform (a q : Nat) (w s : Prop) (x : qualification «rav-nachman-b-yaakov» a q w s) : (w ↔ s) ∧ (¬w ↔ a≥q+1) := by
  unfold qualification at *
  grind

theorem failure (q : Nat) (h : q>0) : qualification «rav-nachman-b-yaakov» q q True True ∧ qualification «rav-nachman-b-yaakov» (q+1) q False False ∧ ¬qualification «rav-nachman-b-yaakov» (q+1) q True False := by
  unfold qualification at *
  grind

end Talmud.QuarterLogChallenge
