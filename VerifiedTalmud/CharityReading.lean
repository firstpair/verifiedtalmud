import VerifiedTalmud.Catalog

namespace Talmud.CharityReading
open Catalog
set_option autoImplicit false

def readings (p : Person) (c u b : Prop) := p=«rabbi-akiva» ∧ ((c → b) ∧ (b → u))

theorem stronger (c u b : Prop) (h : readings «rabbi-akiva» c u b) (x : c) : u ∧ b := by
  unfold readings at *
  grind

theorem distinction : ¬readings «rabbi-akiva» True True False ∧ readings «rabbi-akiva» False True False := by
  unfold readings at *
  grind

end Talmud.CharityReading
