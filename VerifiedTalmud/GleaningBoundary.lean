import VerifiedTalmud.Catalog
/-! 113b:7. INFERENCE Reconstruct a strict threshold from the two observations in Rabbi Elazar’s reading of Boaz and Ruth. -/
namespace Talmud.GleaningBoundary
open Catalog

def fits (observer gleaner : Person) (cut : Nat) :=
  observer = «boaz» ∧ gleaner = «ruth» ∧ 2 < cut ∧ ¬3 < cut

theorem unique (n : Nat) : fits «boaz» «ruth» n ↔ n = 3 := by
  simp [fits]
  omega

theorem extend (cut n : Nat) (h : fits «boaz» «ruth» cut) : n < cut ↔ n ≤ 2 := by
  rw [(unique cut).mp h]
  omega

end Talmud.GleaningBoundary
