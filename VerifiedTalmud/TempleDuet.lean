import VerifiedTalmud.Catalog
/-! Rosh Hashanah 27a:12–14. SOURCE: Rava restricts the combined sounding.
MODEL: the Temple permits both. Elsewhere the two instruments exclude one
another. Do not infer that silence suffices to fulfill an obligation. -/
namespace Talmud.TempleDuet
open Catalog

def compatible (p : Person) (temple horn trumpets : Bool) :=
  p = «rava» ∧ (temple = true ∨ ¬(horn = true ∧ trumpets = true))

theorem together (t : Bool) : compatible «rava» t true true ↔ t = true := by
  simp [compatible]

theorem outside (s t : Bool) (h : s = true ∨ t = true) :
    compatible «rava» false s t ↔ s ≠ t := by
  cases s <;> cases t <;> simp_all [compatible]

theorem symmetry (s t : Bool) :
    compatible «rava» false s t ↔ compatible «rava» false t s := by
  simp [compatible,and_comm]

theorem silence : compatible «rava» false false false ∧ ¬(false ≠ false) := by
  simp [compatible]

end Talmud.TempleDuet
