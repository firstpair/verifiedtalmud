import VerifiedTalmud.Catalog
/-! 103a:13. Count letters written. Also not. -/
namespace Talmud.NotEvenOneLetter
open Catalog

def words : List String := ["אי", "מאחת", "יכול", "אפילו", "לא", "כתב", "אלא", "אות", "אחת", "ולא", "ארג", "אלא", "חוט", "אחד", "ולא", "עשה", "אלא", "בית", "אחד", "בנפה"]

abbrev liable3111 (letters : Nat) : Bool := letters ≥ 2

theorem textualCase  :
    ((words.drop 0).take 9 = ["אי", "מאחת", "יכול", "אפילו", "לא", "כתב", "אלא", "אות", "אחת"]) ∧
    (liable3111 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["ולא", "ארג", "אלא", "חוט", "אחד"]) ∧
    (liable3111 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotEvenOneLetter
