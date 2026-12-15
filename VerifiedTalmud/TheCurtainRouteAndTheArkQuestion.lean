import VerifiedTalmud.Catalog
/-! 52b:8–10. Record the outer opening, inner opening and destination as successive waypoints. Leaving by the entry route reverses them. Under the question’s premises the paired curtains point to the Second Temple and a present Ark to the First. This records the difficulty before reinterpretation. -/
namespace Talmud.TheCurtainRouteAndTheArkQuestion
open Catalog

def paragraph8 : List String := ["מתני׳", "החיצונה", "היתה", "פרופה", "מן", "הדרום", "ופנימית", "מן", "הצפון", "מהלך", "ביניהן", "עד", "שמגיע", "לצפון", "הגיע", "לצפון", "הופך", "פניו", "לדרום", "מהלך", "לשמאלו", "עם", "הפרוכת", "עד", "שהוא", "מגיע", "לארון"]
def paragraph9 : List String := ["הגיע", "לארון", "נותן", "את", "המחתה", "בין", "שני", "הבדים", "צבר", "את", "הקטרת", "על", "גבי", "גחלים", "ונתמלא", "כל", "הבית", "כולו", "עשן", "יצא", "ובא", "לו", "בדרך", "בית", "כניסתו", "ומתפלל", "תפלה", "קצרה", "בבית", "החיצון", "ולא", "היה", "מאריך", "בתפלתו", "שלא", "להבעית", "את", "ישראל"]
def paragraph10 : List String := ["גמ׳", "במאי", "עסקינן", "אילימא", "במקדש", "ראשון", "מי", "הוו", "פרוכת", "אלא", "במקדש", "שני", "מי", "הוה", "ארון"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
inductive Stop where | south | north | ark deriving DecidableEq
open Stop
abbrev route := [south,north,ark]
abbrev literalFit (firstTemple : Bool) := ((!firstTemple) && firstTemple)

theorem textualCase  :
    ((words.drop 1).take 8 = ["החיצונה", "היתה", "פרופה", "מן", "הדרום", "ופנימית", "מן", "הצפון"] ∧
     (words.drop 23).take 4 = ["עד", "שהוא", "מגיע", "לארון"] ∧
     (words.drop 46).take 6 = ["יצא", "ובא", "לו", "בדרך", "בית", "כניסתו"]) ∧
    (route.reverse = [ark,north,south] ∧ route.reverse.reverse = route) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 68).take 12 = ["אילימא", "במקדש", "ראשון", "מי", "הוו", "פרוכת", "אלא", "במקדש", "שני", "מי", "הוה", "ארון"]) ∧
    (literalFit f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheCurtainRouteAndTheArkQuestion
