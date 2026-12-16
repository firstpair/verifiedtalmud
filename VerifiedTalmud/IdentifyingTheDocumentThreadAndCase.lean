import VerifiedTalmud.Catalog
/-! 28a:9–11. A hole beside a particular letter or the measured length of the thread supplies a precise mark. The dimensions of the document and the mere color of the thread are rejected as easily observed. His usual storage practice is known to her. The case alone cannot establish delivery even when both agree on its description. -/
namespace Talmud.IdentifyingTheDocumentThreadAndCase
open Catalog

def paragraph9 : List String := ["הוא", "אומר", "סימני", "הגט", "והיא", "אומרת", "סימני", "הגט", "ינתן", "לה", "במאי", "אילימא", "במדת", "ארכו", "ורחבו", "דלמא", "בהדי", "דנקיט", "ליה", "חזיתיה", "אלא", "נקב", "יש", "בו", "בצד", "אות", "פלוני"]
def paragraph10 : List String := ["הוא", "אומר", "סימני", "החוט", "והיא", "אומרת", "סימני", "החוט", "ינתן", "לה", "במאי", "אילימא", "בחיורא", "ובסומקא", "ודלמא", "בהדי", "דנקיט", "ליה", "חזיתיה", "אלא", "במדת", "ארכו"]
def paragraph11 : List String := ["הוא", "אומר", "בחפיסה", "והיא", "אומרת", "בחפיסה", "ינתן", "לו", "מ\"ט", "מידע", "ידעה", "דכל", "מה", "דאית", "ליה", "בחפיסה", "הוא", "דמנח", "ליה:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev wife120 (caseOnly precise : Bool) := !caseOnly && precise

theorem textualCase  :
    ((words.drop 21).take 6 = ["נקב", "יש", "בו", "בצד", "אות", "פלוני"] ∧
     (words.drop 46).take 3 = ["אלא", "במדת", "ארכו"]) ∧
    (wife120 false true = true ∧ wife120 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 49).take 8 = ["הוא", "אומר", "בחפיסה", "והיא", "אומרת", "בחפיסה", "ינתן", "לו"]) ∧
    (wife120 true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IdentifyingTheDocumentThreadAndCase
