import VerifiedTalmud.Catalog
/-! 11b:21. The previous paragraph lists tribal images. The first clause retains each such image where it is already supplied. The argument applies Ezekiel’s collective image to the entire people. It adds coverage exactly where a separate comparison was missing, without assigning each tribe its own animal. -/
namespace Talmud.ACollectiveImageForTheRemainingTribes
open Catalog

def words : List String := ["דכתיב", "ביה", "כתיב", "ביה", "ודלא", "כתיב", "ביה", "כתיב", "(ביה)", "(יחזקאל", "יט,", "ב)", "מה", "אמך", "לביא", "בין", "אריות", "רבצה", "וגו'"]

abbrev compared898 (individual collective : Bool) := individual || collective

theorem textualCase (collective : Bool) :
    ((words.drop 0).take 4 = ["דכתיב", "ביה", "כתיב", "ביה"]) ∧
    (compared898 true collective = true) := by
  refine ⟨by decide, ?_⟩
  cases collective <;> decide

theorem consequence (individual : Bool) :
    ((words.drop 4).take 3 = ["ודלא", "כתיב", "ביה"] ∧
     (words.drop 12).take 6 = ["מה", "אמך", "לביא", "בין", "אריות", "רבצה"]) ∧
    (compared898 individual true ≠ compared898 individual false ↔ individual = false) := by
  refine ⟨by decide, ?_⟩
  cases individual <;> decide

end Talmud.ACollectiveImageForTheRemainingTribes
