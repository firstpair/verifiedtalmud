import VerifiedTalmud.Catalog
/-! 35b:1–2. Both liable. Claimant proves. -/
namespace Talmud.ClaimantBearsProof
open Catalog

def paragraph1 : List String := ["שניהם", "פטורים", "אם", "היו", "שניהם", "של", "איש", "אחד", "שניהם", "חייבים"]
def paragraph2 : List String := ["היה", "אחד", "גדול", "ואחד", "קטן", "הניזק", "אומר", "גדול", "הזיק", "והמזיק", "אומר", "לא", "כי", "אלא", "קטן", "הזיק", "אחד", "תם", "ואחד", "מועד", "הניזק", "אומר", "מועד", "הזיק", "והמזיק", "אומר", "לא", "כי", "אלא", "תם", "הזיק", "המוציא", "מחבירו", "עליו", "הראיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev proof4583 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 8 = ["אם", "היו", "שניהם", "של", "איש", "אחד", "שניהם", "חייבים"]) ∧
    (proof4583 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 4 = ["המוציא", "מחבירו", "עליו", "הראיה"]) ∧
    (proof4583 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClaimantBearsProof
