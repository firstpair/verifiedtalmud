import VerifiedTalmud.Catalog
/-! 29b:6, 29b:7. Use Rav Pappa’s reading for Bar Padda. No other sanctity has been imposed in the meantime. Treat the declaration as transferred, and count completed days. Allow retraction during the interval on one view of betrothal. At day thirty the analogy predicts the same result unless the right of retraction exists and was exercised. -/
namespace Talmud.WithdrawalWithinTheThirtyDays
open Catalog

def paragraph6 : List String := ["פשיטא", "לא", "צריכא", "דהדר", "ביה"]
def paragraph7 : List String := ["הניחא", "למאן", "דאמר", "אינה", "חוזרת", "אלא", "למאן", "דאמר", "חוזרת", "מאי", "איכא", "למימר"]
def context29bp4 : List String := ["אמר", "רב", "פפא", "אמר", "לך", "בר", "פדא", "הכי", "קאמר", "אם", "לא", "אמר", "מעכשיו", "שלמים", "לאחר", "ל'", "יום", "עולה", "הוי"]
def context29bp5 : List String := ["מידי", "דהוה", "האומר", "לאשה", "התקדשי", "לי", "לאחר", "ל'", "יום", "דמקודשת", "ואף", "על", "פי", "שנתעכלו", "המעות"]
def context29bp8 : List String := ["אפילו", "למאן", "דאמר", "התם", "חוזרת", "הכא", "שאני", "דאמירתו", "לגבוה", "כמסירתו", "להדיוט"]
def words : List String := paragraph6 ++ paragraph7

def effective (day : Nat) (sacred revocable withdraws : Bool) : Bool :=
  decide (30 ≤ day) && (sacred || !(revocable && withdraws))

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context29bp4.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «bar-padda» then decide ((context29bp4.drop 5).take 2 = ["בר", "פדא"]) else
  false

theorem ripens (n : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «bar-padda» = true ∧
     (context29bp8.drop 7).take 4 = ["דאמירתו", "לגבוה", "כמסירתו", "להדיוט"] ∧
     (words.drop 0).take 5 = ["פשיטא", "לא", "צריכא", "דהדר", "ביה"]) ∧
    (effective n true true true = true ↔ 30 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [effective]

theorem analogy (r w : Bool) :
    ((context29bp5.drop 4).take 5 = ["התקדשי", "לי", "לאחר", "ל'", "יום"] ∧
     (context29bp8.drop 7).take 4 = ["דאמירתו", "לגבוה", "כמסירתו", "להדיוט"] ∧
     (words.drop 10).take 7 = ["אלא", "למאן", "דאמר", "חוזרת", "מאי", "איכא", "למימר"]) ∧
    (effective 30 true r w ≠ effective 30 false r w ↔ r = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.WithdrawalWithinTheThirtyDays
