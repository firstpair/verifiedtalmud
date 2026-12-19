import VerifiedTalmud.Catalog
/-! 3a:3–9. Take weeding, tree trimming and fertilizing as representatives of the three added lists. Keep the maintenance examples outside the prohibition in this comparison with sowing. On the reply the extra restrictions are rabbinic. Only the two primary labors and the two separately written derivatives enter this liability rule. -/
namespace Talmud.SabbaticalProhibitionsAndLiability
open Catalog

def paragraph3 : List String := ["למימרא", "דאהני", "תולדות", "מיחייב", "אאחרנייתא", "לא", "מיחייב"]
def paragraph4 : List String := ["ולא", "והתניא", "שדך", "לא", "תזרע", "וכרמך", "לא", "תזמור", "אין", "לי", "אלא", "זירוע", "וזימור", "מנין", "לניכוש", "ולעידור", "ולכיסוח", "ת\"ל", "שדך", "לא", "כרמך", "לא", "לא", "כל", "מלאכה", "שבשדך", "ולא", "כל", "מלאכה", "שבכרמך"]
def paragraph5 : List String := ["מנין", "שאין", "מקרסמין", "ואין", "מזרדין", "ואין", "מפסגין", "באילן", "ת\"ל", "שדך", "לא", "כרמך", "לא", "לא", "כל", "מלאכה", "שבשדך", "ולא", "כל", "מלאכה", "שבכרמך"]
def paragraph6 : List String := ["מנין", "שאין", "מזבלין", "ואין", "מפרקין", "ואין", "מאבקין", "ואין", "מעשנין", "באילן", "ת\"ל", "שדך", "לא", "כרמך", "לא", "כל", "מלאכה", "שבשדך", "לא", "וכל", "מלאכה", "שבכרמך", "לא"]
def paragraph7 : List String := ["יכול", "לא", "יקשקש", "תחת", "הזיתים", "ולא", "יעדר", "תחת", "הגפנים", "ולא", "ימלא", "נקעים", "מים", "ולא", "יעשה", "עוגיות", "לגפנים", "ת\"ל", "שדך", "לא", "תזרע"]
def paragraph8 : List String := ["זריעה", "בכלל", "היתה", "ולמה", "יצתה", "להקיש", "אליה", "לומר", "לך", "מה", "זריעה", "מיוחדת", "עבודה", "שבשדה", "ושבכרם", "אף", "כל", "שהיא", "עבודה", "שבשדה", "ושבכרם"]
def paragraph9 : List String := ["מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context3ap2 : List String := ["מכדי", "זמירה", "בכלל", "זריעה", "ובצירה", "בכלל", "קצירה", "למאי", "הלכתא", "כתבינהו", "רחמנא"]
inductive Work where
  | sow | prune | harvest | pick | weed | trim | fertilize | sustain
  deriving DecidableEq
def specified : Work → Bool
  | .sow | .prune | .harvest | .pick => true
  | _ => false
def forbidden (w : Work) := specified w || w != .sustain
def lashes (expand : Bool) (w : Work) := specified w || (expand && forbidden w)

theorem textualCase (w : Work) :
    ((words.drop 1).take 6 = ["דאהני", "תולדות", "מיחייב", "אאחרנייתא", "לא", "מיחייב"] ∧
     (words.drop 21).take 3 = ["לניכוש", "ולעידור", "ולכיסוח"] ∧
     (words.drop 38).take 7 = ["שאין", "מקרסמין", "ואין", "מזרדין", "ואין", "מפסגין", "באילן"] ∧
     (words.drop 59).take 2 = ["שאין", "מזבלין"] ∧
     (words.drop 81).take 5 = ["יכול", "לא", "יקשקש", "תחת", "הזיתים"] ∧
     (words.drop 114).take 3 = ["עבודה", "שבשדה", "ושבכרם"]) ∧
    ((context3ap2.drop 1).take 6 = ["זמירה", "בכלל", "זריעה", "ובצירה", "בכלל", "קצירה"] ∧ (lashes true w ≠ lashes false w ↔ w = .weed ∨ w = .trim ∨ w = .fertilize)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Work) :
    ((words.drop 123).take 4 = ["מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    ((context3ap2.drop 1).take 6 = ["זמירה", "בכלל", "זריעה", "ובצירה", "בכלל", "קצירה"] ∧ ((lashes false w = true → forbidden w = true) ∧ (forbidden w = true ∧ lashes false w = false ↔ w ≠ .sustain ∧ specified w = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SabbaticalProhibitionsAndLiability
