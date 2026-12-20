import VerifiedTalmud.Catalog
/-! 113b:3–4. Hold other bars to generalization aside. On the approach that two parallel instances do not teach a general rule, doubling the examples changes the transfer. The alternative approach is unaffected. Read the two restrictive expressions as independent evidence against limiting every unqualified kid to goats. This shared obstacle removes the dependency on the disputed transfer rule. -/
namespace Talmud.TwoExpressMentionsOfGoats
open Catalog

def paragraph3 : List String := ["ולילף", "מיניה", "הוו", "להו", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]
def paragraph4 : List String := ["הניחא", "למ\"ד", "אין", "מלמדין", "אלא", "למ\"ד", "מלמדין", "מאי", "איכא", "למימר", "תרי", "מיעוטי", "כתיבי", "עזים", "העזים"]
def context113bp1 : List String := ["כאן", "גדי", "עזים", "הא", "כל", "מקום", "שנאמר", "גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"]
def context113bp2 : List String := ["ולילף", "מיניה", "כתיב", "קרא", "אחרינא", "(בראשית", "כז,", "טז)", "ואת", "עורות", "גדיי", "העזים", "כאן", "גדיי", "העזים", "הא", "כל", "מקום", "שנאמר", "גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"]
def words : List String := paragraph3 ++ paragraph4

def transferable (multiple generalize limited : Bool) := (!multiple || generalize) && !limited

theorem repetition (policy : Bool) :
    ((context113bp1.drop 0).take 3 = ["כאן", "גדי", "עזים"] ∧
     (context113bp2.drop 8).take 4 = ["ואת", "עורות", "גדיי", "העזים"] ∧
     (words.drop 4).take 4 = ["שני", "כתובין", "הבאין", "כאחד"]) ∧
    (transferable false policy false ≠ transferable true policy false ↔ policy = false) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> decide

theorem limitation (policy : Bool) :
    ((context113bp1.drop 0).take 3 = ["כאן", "גדי", "עזים"] ∧
     (context113bp2.drop 8).take 4 = ["ואת", "עורות", "גדיי", "העזים"] ∧
     (context113bp2.drop 19).take 6 = ["גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"] ∧
     (words.drop 19).take 11 = ["אלא", "למ\"ד", "מלמדין", "מאי", "איכא", "למימר", "תרי", "מיעוטי", "כתיבי", "עזים", "העזים"]) ∧
    (transferable true policy true = false ∧ (transferable true policy false ≠ transferable true policy true ↔ policy = true)) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> decide

end Talmud.TwoExpressMentionsOfGoats
