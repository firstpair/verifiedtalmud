import VerifiedTalmud.Catalog

namespace Talmud.TroughDimensions
open Catalog

/- SOURCE: Eruvin 20b:6–7.
MODELING: Use Abaye’s trough dimensions as an exact example in handbreadths. Assume a rectangular cross-section. The decree about the bucket is independent of the arithmetic. -/

def fits (p : Person) (height : Nat) (width : Nat) := p=abaye ∧ (height=10 ∧ width=4)

theorem criterion (height : Nat) (width : Nat) (h : fits abaye height width) : height*width=40 := by
  obtain ⟨_,rfl,rfl⟩ := h
  rfl

theorem consequence (height : Nat) (width : Nat) (h : height+width=14) : fits abaye height width ↔ width=4 := by
  unfold fits at *
  grind

end Talmud.TroughDimensions
