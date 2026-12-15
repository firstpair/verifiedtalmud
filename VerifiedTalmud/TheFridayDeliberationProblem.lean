import VerifiedTalmud.Catalog
/-! 35a:9–11. Assume a possible adverse verdict. Encode the overnight requirement, Sabbath restriction and daylight requirement as separate exclusions. Deferred means delay after judgment. Sunday means delaying judgment itself. The scribes preserve words while unspoken reasoning may be lost. -/
namespace Talmud.TheFridayDeliberationProblem
open Catalog

def paragraph9 : List String := ["לפיכך", "אין", "דנין", "כו':", "מ\"ט"]
def paragraph10 : List String := ["משום", "דלא", "אפשר", "היכי", "ליעבד", "לידייניה", "במעלי", "שבתא", "וליגמריה", "לדיניה", "במעלי", "שבתא", "דילמא", "חזו", "טעם", "לחובה", "ובעו", "למיעבד", "הלנת", "דין", "לדייניה", "במעלי", "שבתא", "וליגמריה", "בשבתא", "וליקטליה", "בשבתא", "אין", "רציחה", "דוחה", "את", "שבת", "וליקטליה", "לאורתא", "נגד", "השמש", "בעינן"]
def paragraph11 : List String := ["וליגמרי'", "לדיניה", "בשבתא", "וליקטליה", "בחד", "בשבתא", "נמצא", "אתה", "מענה", "את", "דינו", "נידייניה", "במעלי", "שבתא", "ונגמריה", "בחד", "בשבתא", "מינשו", "טעמייהו", "אף", "על", "גב", "דשני", "סופרי", "הדיינין", "עומדים", "לפניהם", "וכותבין", "דברי", "המזכין", "ודברי", "המחייבין", "נהי", "דבפומא", "כתבין", "ליבא", "דאינשי", "אינשי", "הלכך", "לא", "אפשר"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Plan where | sameDay | sabbath | night | deferred | sunday deriving DecidableEq
abbrev viable (preserveReasons : Bool) (p : Plan) :=
  let overnight := p != .sameDay
  let permittedDay := p != .sabbath
  let daylight := p != .night
  let prompt := p != .deferred
  let recalled := p != .sunday || preserveReasons
  overnight && permittedDay && daylight && prompt && recalled

theorem textualCase (keep : Bool) :
    ((words.drop 17).take 8 = ["דילמא", "חזו", "טעם", "לחובה", "ובעו", "למיעבד", "הלנת", "דין"] ∧
     (words.drop 32).take 5 = ["אין", "רציחה", "דוחה", "את", "שבת"] ∧
     (words.drop 39).take 3 = ["נגד", "השמש", "בעינן"]) ∧
    (viable keep .sameDay = false ∧ viable keep .sabbath = false ∧ viable keep .night = false) := by
  refine ⟨by decide, ?_⟩
  cases keep <;> decide

theorem consequence (p : Plan) :
    ((words.drop 48).take 5 = ["נמצא", "אתה", "מענה", "את", "דינו"] ∧
     (words.drop 59).take 2 = ["מינשו", "טעמייהו"] ∧
     (words.drop 74).take 9 = ["נהי", "דבפומא", "כתבין", "ליבא", "דאינשי", "אינשי", "הלכך", "לא", "אפשר"]) ∧
    (viable false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheFridayDeliberationProblem
