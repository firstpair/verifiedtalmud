import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 48a:12–13. Events are numbered: 0 the end of the Sanhedrin, 1 the death of the early prophets, 2 the destruction of the Temple. With the Sanhedrin, song ceased from banquet halls. The Urim and Tummim ceased with the early prophets; with the Temple’s destruction three things ceased, the shamir, the honeycomb and men of faith. -/
namespace Talmud.WhatCeasedWithTheSanhedrinAndTheTemple
open Catalog

def paragraph12 : List String := ["מתני׳", "משבטלה", "סנהדרין", "בטל", "השיר", "מבית", "המשתאות", "שנאמר", "(ישעיהו", "כד,", "ט)", "בשיר", "לא", "ישתו", "יין", "וגו'"]
def paragraph13 : List String := ["משמתו", "נביאים", "הראשונים", "בטלו", "אורים", "ותומים", "משחרב", "בהמ\"ק", "בטל", "השמיר", "ונופת", "צופים", "ופסקו", "אנשי", "אמנה", "מישראל", "שנאמר", "(תהלים", "יב,", "ב)", "הושיעה", "ה'", "כי", "גמר", "חסיד", "וגו'"]

def words : List String := paragraph12 ++ paragraph13
abbrev ceasedWith (event : Nat) : List String := if event = 0 then ["שיר"] else if event = 1 then ["אורים ותומים"] else ["שמיר", "נופת צופים", "אנשי אמנה"]


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph12.drop 8).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (participant «isaiah» = true) ∧
    (((words.drop 1).take 6 = ["משבטלה", "סנהדרין", "בטל", "השיר", "מבית", "המשתאות"]) ∧
    (ceasedWith 0 = ["שיר"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «isaiah» = true) ∧
    (((words.drop 16).take 6 = ["משמתו", "נביאים", "הראשונים", "בטלו", "אורים", "ותומים"]) ∧
    (ceasedWith 1 = ["אורים ותומים"] ∧ (ceasedWith 2).length = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatCeasedWithTheSanhedrinAndTheTemple
