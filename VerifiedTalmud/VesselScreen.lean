import VerifiedTalmud.Catalog

namespace Talmud.VesselScreen
open Catalog
set_option autoImplicit false

def excluded (p : Person) (newClay water : Prop) := p = «rabbi-yose-b-chalafta» ∧ newClay ∧ water

theorem separate (a b c d : Prop) :
    (¬excluded «rabbi-yose-b-chalafta» a b ∧ ¬excluded «rabbi-yose-b-chalafta» c d ∧ excluded «rabbi-yose-b-chalafta» (a ∨ c) (b ∨ d)) ↔
    (a ∧ ¬b ∧ ¬c ∧ d) ∨ (¬a ∧ b ∧ c ∧ ¬d) := by
  unfold excluded at *
  grind

theorem preserve (a b c d : Prop) (x : excluded «rabbi-yose-b-chalafta» a b) (y : excluded «rabbi-yose-b-chalafta» c d) :
    excluded «rabbi-yose-b-chalafta» a d ∧ excluded «rabbi-yose-b-chalafta» c b := by
  unfold excluded at *
  grind

end Talmud.VesselScreen
