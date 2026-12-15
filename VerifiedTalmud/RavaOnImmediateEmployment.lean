import VerifiedTalmud.Catalog
/-! 87a:3–4. Rava challenges that conclusion. The latter clause supplies a discounted arrangement with work beginning immediately. Hold the advance and discounted rate fixed. The answer turns on whether work starts now. -/
namespace Talmud.RavaOnImmediateEmployment
open Catalog

def paragraph3 : List String := ["אמר", "רבא", "ותסברא", "זלזולי", "בשכירות", "מי", "אסיר", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]
def paragraph4 : List String := ["רישא", "דלא", "קא", "עביד", "בהדיה", "מהשתא", "מיחזי", "כי", "אגר", "נטר", "לי", "סיפא", "דקא", "עביד", "בהדיה", "מהשתא", "לא", "מיחזי", "כי", "אגר", "נטר", "לי:"]

def words : List String := paragraph3 ++ paragraph4
abbrev looksLikeWaiting (discount startsNow : Bool) := discount && !startsNow

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["זלזולי", "בשכירות", "מי", "אסיר"] ∧
     (words.drop 25).take 10 = ["דקא", "עביד", "בהדיה", "מהשתא", "לא", "מיחזי", "כי", "אגר", "נטר", "לי:"]) ∧
    (looksLikeWaiting true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 10 = ["דלא", "קא", "עביד", "בהדיה", "מהשתא", "מיחזי", "כי", "אגר", "נטר", "לי"]) ∧
    (looksLikeWaiting true n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RavaOnImmediateEmployment
