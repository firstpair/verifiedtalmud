import VerifiedTalmud.Catalog

namespace Talmud.AdditionalProhibition
open Catalog

/- SOURCE: Makkot 22a:3.
MODELING: Aha son of Rava challenges the proposed wood by identifying an additional prohibition. Treat the counted entry as already present and keep the other entries fixed. -/

def objection (p : Person) (count : Nat) (total : Nat) := p=«rav-aha-b-rava» ∧ total=count+1

def replacement (count : Nat) (total : Nat) := total=count

theorem fixedList (count : Nat) (total : Nat) : objection «rav-aha-b-rava» count total → ¬replacement count total ∧ count<total := by
  unfold objection replacement at *
  grind

theorem offsettingAdjustment (rest : Nat) (count : Nat) : objection «rav-aha-b-rava» rest count ↔ 0<count ∧ rest=count-1 := by
  unfold objection at *
  grind

end Talmud.AdditionalProhibition
