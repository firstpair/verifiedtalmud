import VerifiedTalmud.Catalog
/-! 3a:1–10. For each act test the opposing description raised in the dialogue. Allow a prior sprinkling before pressing, northern slaughter for lesser offerings, and even a possible location violation in the south. Only the observed lower sprinkling remains diagnostic on those assumptions. Encode the shallow and deep pans as two values. The vessel actually used determines what was brought. A contrary vow remains undischarged even though the new offering stands. -/
namespace Talmud.TheActAndItsDeclaredPurpose
open Catalog

def paragraph1 : List String := ["אמרי", "דילמא", "מיצוי", "דבתר", "הזאה", "הוא", "דאמר", "מר", "מיצה", "דמה", "בכל", "מקום", "במזבח", "כשירה"]
def paragraph2 : List String := ["חטאת", "העוף", "שהזה", "דמה", "למטה", "לשם", "עולת", "העוף", "תרצה", "דמעשיה", "מוכיחין", "עליה", "דחטאת", "עוף", "היא", "דאי", "עולת", "העוף", "היא", "למעלה", "הוה", "עביד", "לה", "ומיצוי", "הוה", "עביד", "ליה"]
def paragraph3 : List String := ["ה\"נ", "אלא", "לפי", "שאין", "המנחות", "דומות", "לזבחים", "קאמר", "לזבחים", "ולא", "לעופות:"]
def paragraph4 : List String := ["קדשי", "קדשים", "ששחטן", "בצפון", "לשם", "קדשים", "קלים", "לירצו", "מעשיהן", "מוכיחין", "עליהן", "דקדשי", "קדשים", "נינהו", "דאי", "קדשים", "קלים", "בדרום", "הוה", "עביד", "להו"]
def paragraph5 : List String := ["אימור", "דאמר", "רחמנא", "אף", "בדרום", "בדרום", "ולא", "בצפון", "מי", "אמר", "דתנן", "שחיטתן", "בכל", "מקום", "בעזרה"]
def paragraph6 : List String := ["קדשים", "קלים", "ששחטן", "בדרום", "לשם", "קדשי", "קדשים", "לירצו", "מעשיהן", "מוכיחין", "עליהן", "דקדשים", "קלים", "נינהו", "דאי", "קדשי", "קדשים", "בצפון", "הוה", "עביד", "להו"]
def paragraph7 : List String := ["אמרי", "קדשי", "קדשים", "נינהו", "ומיעבר", "הוא", "דעבר", "ושחט", "להו", "בדרום"]
def paragraph8 : List String := ["אי", "הכי", "מחבת", "לשם", "מרחשת", "נמי", "האי", "דקא", "קמיץ", "לה", "למרחשת", "אמר", "האי", "במרחשת", "נדר", "והא", "דמייתי", "לה", "במחבת", "דמרחשת", "היא", "ומעבר", "הוא", "דעבר", "ואתייה", "במחבת"]
def paragraph9 : List String := ["התם", "כי", "נמי", "במרחשת", "נדר", "כי", "מייתי", "לה", "במחבת", "מחבת", "הויא"]
def paragraph10 : List String := ["כדתנן", "האומר", "הרי", "עלי", "במחבת", "והביא", "במרחשת", "במרחשת", "והביא", "במחבת", "מה", "שהביא", "הביא", "וידי", "נדרו", "לא", "יצא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context2bp21 : List String := ["עולת", "העוף", "שמיצה", "דמה", "למעלה", "לשם", "חטאת", "העוף", "תרצה", "מעשיה", "מוכיחין", "עליה", "דעולת", "העוף", "היא", "דאי", "חטאת", "העוף", "היא", "למטה", "הוה", "עביד", "לה", "הזאה"]
inductive Observation where
  | pressAbove | sprinkleBelow | north | south
  deriving DecidableEq
def possible (earlier errorAllowed : Bool) : Observation → Bool
  | .pressAbove => earlier
  | .sprinkleBelow => false
  | .north => true
  | .south => errorAllowed
def observedOffering (pan _vow : Bool) := pan
def discharged (pan vow : Bool) := pan == vow

theorem textualCase (act : Observation) :
    ((words.drop 1).take 5 = ["דילמא", "מיצוי", "דבתר", "הזאה", "הוא"] ∧
     (words.drop 16).take 3 = ["שהזה", "דמה", "למטה"] ∧
     (words.drop 49).take 3 = ["לזבחים", "ולא", "לעופות:"] ∧
     (words.drop 54).take 5 = ["ששחטן", "בצפון", "לשם", "קדשים", "קלים"] ∧
     (words.drop 84).take 4 = ["שחיטתן", "בכל", "מקום", "בעזרה"] ∧
     (words.drop 90).take 5 = ["ששחטן", "בדרום", "לשם", "קדשי", "קדשים"] ∧
     (words.drop 113).take 3 = ["ומיעבר", "הוא", "דעבר"]) ∧
    (((context2bp21.drop 0).take 8 = ["עולת", "העוף", "שמיצה", "דמה", "למעלה", "לשם", "חטאת", "העוף"]) ∧ (possible true true act = false ↔ act = .sprinkleBelow)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases act <;> decide

theorem consequence (p v : Bool) :
    ((words.drop 119).take 6 = ["אי", "הכי", "מחבת", "לשם", "מרחשת", "נמי"] ∧
     (words.drop 150).take 6 = ["כי", "מייתי", "לה", "במחבת", "מחבת", "הויא"] ∧
     (words.drop 166).take 7 = ["מה", "שהביא", "הביא", "וידי", "נדרו", "לא", "יצא"]) ∧
    (observedOffering p v = p ∧ (discharged p v = false ↔ observedOffering p v ≠ v)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

end Talmud.TheActAndItsDeclaredPurpose
