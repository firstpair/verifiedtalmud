import VerifiedTalmud.Catalog
/-! 86a:28–29. Start each coordinate at zero, with lower sums better. The full enumeration recovers both unique extremes and the three entries at the middle grade. Swapping coordinates preserves every grade. Use the first pressing for the lamp. The explicit limitation blocks extending that demand to meal offerings. Equal quality across two harvests need not give equal eligibility for the lamp. -/
namespace Talmud.NineOilsAndFiveGrades
open Catalog

def paragraph28 : List String := ["מתני׳", "הראשון", "שבראשון", "אין", "למעלה", "הימנו", "השני", "שבראשון", "והראשון", "שבשני", "שוין", "השלישי", "שבראשון", "והשני", "שבשני", "והראשון", "שבשלישי", "שוין", "השלישי", "שבשני", "והשני", "שבשלישי", "שוין", "השלישי", "שבשלישי", "אין", "למטה", "הימנו"]
def paragraph29 : List String := ["אף", "כל", "המנחות", "היו", "בדין", "שיטענו", "שמן", "זית", "זך", "מה", "מנורה", "שאינה", "לאכילה", "טעונה", "שמן", "זית", "זך", "מנחות", "שהן", "לאכילה", "אינו", "דין", "שיטענו", "שמן", "זית", "זך", "תלמוד", "לאמר", "(שמות", "כז,", "כ)", "זך", "כתית", "למאור", "ואין", "זך", "כתית", "למנחות"]

def words : List String := paragraph28 ++ paragraph29
inductive Order where
  | first | second | third
  deriving DecidableEq
def n : Order → Nat
  | .first => 0
  | .second => 1
  | .third => 2
def grade (harvest pressing : Order) := n harvest + n pressing
def eligible (lamp : Bool) (pressing : Order) := !lamp || pressing == .first

theorem textualCase (a b : Order) :
    ((words.drop 1).take 5 = ["הראשון", "שבראשון", "אין", "למעלה", "הימנו"] ∧
     (words.drop 6).take 5 = ["השני", "שבראשון", "והראשון", "שבשני", "שוין"] ∧
     (words.drop 11).take 7 = ["השלישי", "שבראשון", "והשני", "שבשני", "והראשון", "שבשלישי", "שוין"] ∧
     (words.drop 18).take 5 = ["השלישי", "שבשני", "והשני", "שבשלישי", "שוין"] ∧
     (words.drop 23).take 5 = ["השלישי", "שבשלישי", "אין", "למטה", "הימנו"]) ∧
    (grade a b = grade b a ∧ (grade a b = 0 ↔ a = .first ∧ b = .first) ∧ (grade a b = 2 ↔ (a = .first ∧ b = .third) ∨ (a = .second ∧ b = .second) ∨ (a = .third ∧ b = .first)) ∧ (grade a b = 4 ↔ a = .third ∧ b = .third)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 45).take 9 = ["מנחות", "שהן", "לאכילה", "אינו", "דין", "שיטענו", "שמן", "זית", "זך"] ∧
     (words.drop 59).take 7 = ["זך", "כתית", "למאור", "ואין", "זך", "כתית", "למנחות"]) ∧
    (grade .first .second = grade .second .first ∧ eligible true .second ≠ eligible true .first ∧ eligible false .second = eligible false .first) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineOilsAndFiveGrades
