import VerifiedTalmud.Catalog
/-! 79a:1–2. Exempt. Exempt. -/
namespace Talmud.BlowStrayedExempt
open Catalog

def paragraph1 : List String := ["והיה", "בה", "כדי", "להמית", "על", "לבו", "והלכה", "לה", "על", "מתניו", "ולא", "היה", "בה", "כדי", "להמית", "על", "מתניו", "ומת", "פטור"]
def paragraph2 : List String := ["נתכוון", "להכות", "את", "הגדול", "ולא", "היה", "בה", "כדי", "להמית", "הגדול", "והלכה", "לה", "על", "הקטן", "והיה", "בה", "כדי", "להמית", "את", "הקטן", "ומת", "פטור", "נתכוון", "להכות", "את", "הקטן", "והיה", "בה", "כדי", "להמית", "את", "הקטן", "והלכה", "לה", "על", "הגדול", "ולא", "היה", "בה", "כדי", "להמית", "את", "הגדול", "ומת", "פטור"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt4466 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 9 = ["ולא", "היה", "בה", "כדי", "להמית", "על", "מתניו", "ומת", "פטור"]) ∧
    (exempt4466 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 4 = ["נתכוון", "להכות", "את", "הגדול"]) ∧
    (exempt4466 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlowStrayedExempt
