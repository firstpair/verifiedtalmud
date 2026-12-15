import VerifiedTalmud.Catalog
/-! 41a:9–10. Test the offered evidence only. A neighbor unaware of the true line cannot supply knowing assent merely by helping. Measure both positions from the same origin in Rav Kahana’s field toward the neighbor. The report supplies no distance or numbered identity. -/
namespace Talmud.TheMistakenBoundaryWaiver
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "והא", "אחיל", "דאתא", "וסייע", "בגודא", "בהדאי", "אמר", "ליה", "מחילה", "בטעות", "היא", "את", "גופך", "אי", "הוה", "ידעת", "לא", "עבדת", "כי", "היכי", "דאת", "לא", "הוה", "ידעת", "הוא", "נמי", "לא", "הוה", "ידע"]
def paragraph10 : List String := ["רב", "כהנא", "שקל", "בידקא", "בארעיה", "אזל", "הדר", "גודא", "בארעא", "דלא", "דידיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev waiverEvidence (help knew : Bool) := help && knew
abbrev outside (boundary rebuilt : Nat) := rebuilt - boundary

theorem textualCase (h : Bool) :
    ((words.drop 4).take 4 = ["דאתא", "וסייע", "בגודא", "בהדאי"] ∧
     (words.drop 10).take 3 = ["מחילה", "בטעות", "היא"]) ∧
    (waiverEvidence h false = false ∧ waiverEvidence h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b w : Nat) :
    ((words.drop 31).take 5 = ["רב", "כהנא", "שקל", "בידקא", "בארעיה"] ∧
     (words.drop 37).take 5 = ["הדר", "גודא", "בארעא", "דלא", "דידיה"]) ∧
    (0 < outside b w ↔ b < w) := by
  refine ⟨by decide, ?_⟩
  unfold outside
  omega

end Talmud.TheMistakenBoundaryWaiver
