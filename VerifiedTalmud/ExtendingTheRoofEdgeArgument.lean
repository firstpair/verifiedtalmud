import VerifiedTalmud.Catalog
/-! 94b:5–6. Restrict the comparison to the house. Both readings treat the roof edge as descending over the single breach. Compare the suggested extension with the original distinction without resolving the question. -/
namespace Talmud.ExtendingTheRoofEdgeArgument
open Catalog

def paragraph5 : List String := ["משום", "בית"]
def paragraph6 : List String := ["ובית", "גופיה", "תקשי", "מאי", "שנא", "מרוח", "אחת", "דאמרי'", "פי", "תקרה", "יורד", "וסותם", "מב'", "רוחות", "נמי", "נימא", "פי", "תקרה", "יורד", "וסותם"]

def words : List String := paragraph5 ++ paragraph6
abbrev sealedByEdge (extendRule twoSides : Bool) := !twoSides || extendRule

theorem textualCase (e : Bool) :
    ((words.drop 0).take 2 = ["משום", "בית"] ∧
     (words.drop 5).take 9 = ["מאי", "שנא", "מרוח", "אחת", "דאמרי'", "פי", "תקרה", "יורד", "וסותם"]) ∧
    (sealedByEdge e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    ((words.drop 14).take 8 = ["מב'", "רוחות", "נמי", "נימא", "פי", "תקרה", "יורד", "וסותם"]) ∧
    (sealedByEdge true t ≠ sealedByEdge false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ExtendingTheRoofEdgeArgument
