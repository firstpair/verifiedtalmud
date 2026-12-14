import VerifiedTalmud.Catalog
/-! 59a:2–3. Both rites are described as performed in the afternoon. Each flag records the additional word for evening. Use ordered instants for evening, an intermediate time and morning. -/
namespace Talmud.EveningAndTwilightOrder
open Catalog

def paragraph2 : List String := ["אי", "הכי", "קטרת", "ונרות", "נמי", "נקדמו", "לפסח", "יאוחר", "דבר", "שנאמר", "בו", "בערב", "ובין", "הערבים", "לדבר", "שלא", "נאמר", "בו", "אלא", "בין", "הערבים", "בלבד"]
def paragraph3 : List String := ["שאני", "התם", "דמיעט", "רחמנא", "אותו", "דתניא", "(שמות", "כז,", "כא)", "מערב", "ועד", "בקר", "תן", "לה", "מדתה", "שתהא", "דולקת", "מערב", "עד", "בוקר"]

def words : List String := paragraph2 ++ paragraph3
abbrev later (eveningA eveningB : Bool) := eveningA && !eveningB

theorem textualCase (a b : Bool) :
    ((words.drop 7).take 15 = ["יאוחר", "דבר", "שנאמר", "בו", "בערב", "ובין", "הערבים", "לדבר", "שלא", "נאמר", "בו", "אלא", "בין", "הערבים", "בלבד"]) ∧
    (later a b = true ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (e t m : Nat) :
    ((words.drop 37).take 5 = ["שתהא", "דולקת", "מערב", "עד", "בוקר"]) ∧
    (e ≤ t → t ≤ m → (t - e) + (m - t) = m - e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EveningAndTwilightOrder
