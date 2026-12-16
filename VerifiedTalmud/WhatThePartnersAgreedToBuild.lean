import VerifiedTalmud.Catalog
/-! 2b:2–8. Fix consent to division. If partition means a wall, specific consent matters. If it means division, a wall follows from agreeing to divide. The wall stands in the middle. Once agreed, the obligation includes contributing ground under either reading. -/
namespace Talmud.WhatThePartnersAgreedToBuild
open Catalog

def paragraph2 : List String := ["טעמא", "דרצו", "הא", "לא", "רצו", "אין", "מחייבין", "אותו", "אלמא", "היזק", "ראיה", "לאו", "שמיה", "היזק"]
def paragraph3 : List String := ["ואימא", "מחיצה", "פלוגתא", "כדכתיב", "(במדבר", "לא,", "מג)", "ותהי", "מחצת", "העדה", "וכיון", "דרצו", "בונין", "את", "הכותל", "בעל", "כרחו", "אלמא", "היזק", "ראיה", "שמיה", "היזק"]
def paragraph4 : List String := ["אי", "הכי", "האי", "שרצו", "לעשות", "מחיצה", "שרצו", "לחצות", "מבעי", "ליה", "אלא", "מאי", "גודא", "בונין", "את", "הכותל", "בונין", "אותו", "מבעי", "ליה", "אי", "תנא", "אותו", "הוה", "אמינא", "במסיפס", "בעלמא", "קמ\"ל", "כותל:"]
def paragraph5 : List String := ["בונין", "את", "הכותל", "באמצע", "וכו':", "פשיטא"]
def paragraph6 : List String := ["לא", "צריכא", "דקדים", "חד", "ורצייה", "לחבריה", "מהו", "דתימא", "מצי", "א\"ל", "כי", "איתרצאי", "לך", "באוירא", "בתשמישתא", "לא", "איתרצאי", "לך", "קמ\"ל"]
def paragraph7 : List String := ["והיזק", "ראיה", "לאו", "שמיה", "היזק", "(סימן", "גינה", "כותל", "כופין", "וחולקין", "חלונות", "דרב", "נחמן)"]
def paragraph8 : List String := ["תא", "שמע", "וכן", "בגינה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev wall293 (divisionSuffices divided agreedWall : Bool) := agreedWall || (divisionSuffices && divided)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 101).take 2 = ["דרב", "נחמן)"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 8 = ["טעמא", "דרצו", "הא", "לא", "רצו", "אין", "מחייבין", "אותו"] ∧
     (words.drop 14).take 3 = ["ואימא", "מחיצה", "פלוגתא"] ∧
     (words.drop 26).take 5 = ["בונין", "את", "הכותל", "בעל", "כרחו"]) ∧
    (wall293 false true w ≠ wall293 true true w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 65).take 4 = ["בונין", "את", "הכותל", "באמצע"] ∧
     (words.drop 81).take 9 = ["כי", "איתרצאי", "לך", "באוירא", "בתשמישתא", "לא", "איתרצאי", "לך", "קמ\"ל"]) ∧
    (wall293 d true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhatThePartnersAgreedToBuild
