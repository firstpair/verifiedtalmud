import VerifiedTalmud.Catalog
/-! 11a:8–10. For the oven, rolling describes the motion of hand or foot. For broken door fittings the first answer permits a carpenter’s repair. The oven presser is excluded. In the first distinction offered for the hammer problem, the excluded work is that of a smith. -/
namespace Talmud.FestivalRepairTrades
open Catalog

def paragraph8 : List String := ["שפין", "את", "הסדקין", "ומעגילין", "אותן", "במעגילה:", "השתא", "במעגילה", "אמרת", "שרי", "ביד", "וברגל", "מיבעיא", "הכי", "קאמר", "שפין", "את", "הסדקין", "ומעגילין", "אותן", "כעין", "מעגילה", "ביד", "וברגל", "אבל", "לא", "במחלצים:"]
def paragraph9 : List String := ["הציר", "והצינור", "והקורה", "והמנעול", "והמפתח", "שנשברו", "מתקנן", "במועד:", "ורמינהי", "עד", "ימיו", "היה", "פטיש", "מכה", "בירושלים", "כו'", "עד", "ימיו", "אין", "מכאן", "ואילך", "לא"]
def paragraph10 : List String := ["לא", "קשיא", "כאן", "בדנפחי", "כאן", "בדנגרי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
inductive Method where
  | hand | foot | carpenter | presser | smith
  deriving DecidableEq
def permitted : Method → Bool
  | .hand | .foot | .carpenter => true
  | _ => false

theorem textualCase (x : Method) :
    ((words.drop 20).take 4 = ["כעין", "מעגילה", "ביד", "וברגל"] ∧
     (words.drop 27).take 8 = ["הציר", "והצינור", "והקורה", "והמנעול", "והמפתח", "שנשברו", "מתקנן", "במועד:"]) ∧
    (permitted x = true ↔ x = .hand ∨ x = .foot ∨ x = .carpenter) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [permitted]

theorem consequence (x : Method) :
    ((words.drop 24).take 3 = ["אבל", "לא", "במחלצים:"] ∧
     (words.drop 51).take 4 = ["כאן", "בדנפחי", "כאן", "בדנגרי"]) ∧
    (permitted x = false ↔ x = .presser ∨ x = .smith) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [permitted]

end Talmud.FestivalRepairTrades
