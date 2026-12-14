import VerifiedTalmud.Catalog
/-! 136a:7. Count ritual purity as one domain and eating as a possible second. Rava’s objection starts from a dispute recorded for purity alone. -/
namespace Talmud.DisputeDomainsObjection
open Catalog

def words : List String := ["אמר", "רבא", "אי", "הכי", "אדמיפלגי", "לענין", "טומאה", "וטהרה", "ליפלגי", "לענין", "אכילה"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (p e : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["אדמיפלגי", "לענין", "טומאה", "וטהרה", "ליפלגי", "לענין", "אכילה"]) ∧
    (p = 1 → e ≤ 1 → (p + e = 2 ↔ e = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p e : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבא", "אי", "הכי"]) ∧
    (p = 1 → e = 0 → p + e < 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DisputeDomainsObjection
