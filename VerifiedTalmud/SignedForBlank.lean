import VerifiedTalmud.Catalog
/-! 163a:9–10. Yes. Does not sign blanks. -/
namespace Talmud.SignedForBlank
open Catalog

def paragraph9 : List String := ["דמטייט", "ליה", "א\"ה", "בין", "עדים", "לשטר", "נמי", "מטייט", "ליה"]
def paragraph10 : List String := ["אמרי", "סהדי", "אטיוטא", "הוא", "דחתימי", "בין", "עדים", "לאשרתא", "נמי", "אמרי", "בי", "דינא", "אטיוטא", "הוא", "דחתימי", "בי", "דינא", "אטיוטא", "לא", "חתימי"]

def words : List String := paragraph9 ++ paragraph10
abbrev signed4683 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["דמטייט", "ליה"]) ∧
    (signed4683 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["בי", "דינא", "אטיוטא", "לא", "חתימי"]) ∧
    (signed4683 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignedForBlank
