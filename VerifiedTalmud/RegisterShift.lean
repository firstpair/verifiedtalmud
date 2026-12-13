import VerifiedTalmud.Catalog

namespace Talmud.RegisterShift
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:12:3.
MODELING: The two descriptions distinguish elevated from low speech and sacred from ordinary language. Compare the proposed classification criteria without assuming that volume and language coincide. -/

def registerShift (high : Prop) (sacred : Prop) (first : Prop) := (first ↔ high) ∧ (first ↔ sacred)

theorem criterion (high : Prop) (sacred : Prop) (first : Prop) (h : registerShift high sacred first) : high ↔ sacred := by
  unfold registerShift at *
  grind

theorem consequence (high : Prop) (sacred : Prop) (first : Prop) (h : ¬(high ↔ sacred)) : ¬registerShift high sacred first := by
  unfold registerShift at *
  grind

end Talmud.RegisterShift
