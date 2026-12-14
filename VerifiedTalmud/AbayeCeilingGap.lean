import VerifiedTalmud.Catalog
/-! 79a:17. Measure in integral subdivisions of a handbreadth. The positive shortfall is at most three handbreadths, so the ten-high straw fits. For a fixed straw height of ten handbreadths, vary only the ceiling height. Assume the straw fits. -/
namespace Talmud.AbayeCeilingGap
open Catalog

def words : List String := ["אמר", "אביי", "הכא", "בבית", "שלשה", "עשר", "חסר", "משהו", "עסקינן", "ותבן", "עשרה"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (d u : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 8 = ["בבית", "שלשה", "עשר", "חסר", "משהו", "עסקינן", "ותבן", "עשרה"]) ∧
    (0 < d → d ≤ 3*u → (13*u-d-10*u) + d = 3*u ∧ 13*u-d-10*u < 3*u) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h u : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 2 = ["ותבן", "עשרה"]) ∧
    (10*u ≤ h → (h - 10*u < 3*u ↔ h < 13*u)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AbayeCeilingGap
