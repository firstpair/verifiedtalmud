import VerifiedTalmud.Catalog
/-! 75a:9–10. Record the source of comparison first and the target second. The baraita is already discussing purity. That context makes purity the source of the comparison. -/
namespace Talmud.CorrectingTheDirectionOfTheWinepressAnalogy
open Catalog

def paragraph9 : List String := ["כדרך", "שאמרו", "ביין", "נסך", "כך", "אמרו", "בטהרות"]
def paragraph10 : List String := ["כלפי", "לייא", "בטהרות", "קיימינן", "אלא", "כדרך", "שאמרו", "בטהרות", "כך", "אמרו", "ביין", "נסך"]

def words : List String := paragraph9 ++ paragraph10
inductive Domain where | purity | wine deriving DecidableEq
open Domain
abbrev initial := (wine,purity)
abbrev corrected := initial.swap

theorem textualCase  :
    ((words.drop 0).take 7 = ["כדרך", "שאמרו", "ביין", "נסך", "כך", "אמרו", "בטהרות"]) ∧
    (initial.1 = wine ∧ initial.2 = purity) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 2 = ["בטהרות", "קיימינן"] ∧
     (words.drop 12).take 7 = ["כדרך", "שאמרו", "בטהרות", "כך", "אמרו", "ביין", "נסך"]) ∧
    (corrected = (purity,wine) ∧ corrected.swap = initial ∧ corrected ≠ initial) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CorrectingTheDirectionOfTheWinepressAnalogy
