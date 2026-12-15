import VerifiedTalmud.Catalog
/-! 24b:8. The objection assumes inclusion of Jubilee. Count forty-eight pundeyon per sela and fifty sela per beit kor. An extra unit each year would add fifty. The aligned explanation describes an approximation. At forty-nine years the one-unit supplement overshoots by just one pundeyon, and no integral constant supplement is exact. -/
namespace Talmud.TheExtraPundeyonQuestion
open Catalog

def words : List String := ["אי", "כרבי", "פונדיון", "מאי", "עבידתיה"]

abbrev cost (years increment : Nat) := years * (48 + increment)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["כרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["אי", "כרבי", "פונדיון", "מאי", "עבידתיה"]) ∧
    (cost 50 0 = 50 * 48 ∧ cost 50 1 = 50 * 48 + 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 3 = ["פונדיון", "מאי", "עבידתיה"]) ∧
    (cost 49 1 = 50 * 48 + 1 ∧ cost 49 n ≠ 50 * 48) := by
  refine ⟨by decide, ?_⟩
  unfold cost
  omega

end Talmud.TheExtraPundeyonQuestion
