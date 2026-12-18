import VerifiedTalmud.Catalog
/-! 12a:4–5. Rabbi Abba asks Rav Huna at 12a:2. Use discrete time units for the distinction in the first account without assigning a duration to the interval. The second account considers a provisional offering and the possibility that misgivings lead to withdrawal. Model the stated concern alone. -/
namespace Talmud.TheShortIntervalAndTheTwoQuestions
open Catalog

def paragraph4 : List String := ["הוי", "וסת", "שאמרו", "לקנוח", "ולא", "לבדיקה", "אלא", "מהו", "שתקנח"]
def paragraph5 : List String := ["איכא", "דאמרי", "הכי", "בעא", "מיניה", "אשה", "מהו", "שתבדוק", "עצמה", "כדי", "לחייב", "בעלה", "אשם", "תלוי", "אמר", "לו", "לא", "תבדוק", "ותבדוק", "ומה", "בכך", "א\"כ", "לבו", "נוקפו", "ופורש"]

def words : List String := paragraph4 ++ paragraph5
def context12ap2 : List String := ["בעא", "מיניה", "רבי", "אבא", "מרב", "הונא", "אשה", "מהו", "שתבדוק", "עצמה", "כשיעור", "וסת", "כדי", "לחייב", "בעלה", "חטאת"]
abbrev separates2074 (wipe exam interval : Nat) := wipe ≤ interval ∧ interval < exam
abbrev concern2074 (uncertain scruple : Bool) := uncertain && scruple
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((context12ap2.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «rav-huna» then decide ((context12ap2.drop 4).take 2 = ["מרב", "הונא"]) else
  false

theorem textualCase (w e t : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["הוי", "וסת", "שאמרו", "לקנוח", "ולא", "לבדיקה"]) ∧
    (separates2074 w e t → w + 1 ≤ e) := by
  refine ⟨by decide, ?_⟩
  unfold separates2074
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 9).take 2 = ["איכא", "דאמרי"] ∧
     (words.drop 21).take 2 = ["אשם", "תלוי"] ∧
     (words.drop 30).take 4 = ["א\"כ", "לבו", "נוקפו", "ופורש"]) ∧
    (concern2074 true s ≠ concern2074 false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheShortIntervalAndTheTwoQuestions
