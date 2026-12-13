import VerifiedTalmud.Catalog

namespace Talmud.ValleyBounds
open Catalog

/- SOURCE: Bava Batra 61b:5–9.
MODELING: Nahman’s field within a valley under mixed local usage. Read the missing no-reservation clause as evidence for a limited sale despite the outer description. Model strict containment. -/

def limited (p : Person) (field : Nat) (valley : Nat) := p=«rav-nachman-b-yaakov» ∧ (field<valley)

theorem criterion (field : Nat) (valley : Nat) : limited «rav-nachman-b-yaakov» field valley ↔ 0<valley-field := by
  unfold limited at *
  grind

theorem consequence (field : Nat) (valley : Nat) (k : Nat) (h : limited «rav-nachman-b-yaakov» field valley) : valley+k-field=valley-field+k := by
  unfold limited at *
  grind

end Talmud.ValleyBounds
