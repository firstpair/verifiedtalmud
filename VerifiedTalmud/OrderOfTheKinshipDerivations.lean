import VerifiedTalmud.Catalog
/-! 75a:18–20. Treat the two cases introduced together as both already established. A new deduction needs an established basis and an outstanding target. The proposed basis is still unproved at this stage. This models the objection to derivation order only. -/
namespace Talmud.OrderOfTheKinshipDerivations
open Catalog

def paragraph18 : List String := ["מנין", "לעשות", "למטה", "כלמעלה", "נאמר", "כאן", "זמה", "ונאמר", "להלן", "זמה", "מה", "להלן", "למטה", "כלמעלה", "אף", "כאן", "למטה", "כלמעלה", "ומה", "כאן", "למעלה", "כלמטה", "אף", "להלן", "למעלה", "כלמטה"]
def paragraph19 : List String := ["אמר", "מר", "מנין", "לעשות", "זכרים", "כנקבות", "מאי", "זכרים", "כנקבות", "אילימא", "בת", "בנה", "כבת", "בתה", "בהדי", "הדדי", "קאתיאן"]
def paragraph20 : List String := ["אלא", "אם", "חמיו", "כאם", "חמותו", "השתא", "אם", "חמותו", "לא", "קמה", "לן", "אם", "חמיו", "מיהדר", "עלה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev newInference (basis target : Bool) := basis && !target

theorem textualCase  :
    ((words.drop 32).take 3 = ["מאי", "זכרים", "כנקבות"] ∧
     (words.drop 36).take 7 = ["בת", "בנה", "כבת", "בתה", "בהדי", "הדדי", "קאתיאן"]) ∧
    (newInference true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 43).take 5 = ["אלא", "אם", "חמיו", "כאם", "חמותו"] ∧
     (words.drop 48).take 6 = ["השתא", "אם", "חמותו", "לא", "קמה", "לן"]) ∧
    (newInference false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OrderOfTheKinshipDerivations
