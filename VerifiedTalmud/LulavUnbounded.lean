import VerifiedTalmud.Catalog

namespace Talmud.LulavUnbounded
open Catalog

/- SOURCE: Menachot 42a:1–2.
MODELING: Use the three-handbreadth test in the argument interpreting no measure as no upper limit. Treat the shaking condition as satisfied independently. -/

def meets (height : Nat) := 3≤height

theorem noCeiling (putativeLimit : Nat) : ∃ n, putativeLimit<n ∧ meets n := by
  exact ⟨putativeLimit+3,by unfold meets <;> grind⟩

theorem failureBelowMinimum (height : Nat) : ¬meets height ∧ meets (height+1) ↔ height=2 := by
  unfold meets at *
  grind

end Talmud.LulavUnbounded
