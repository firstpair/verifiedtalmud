import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoLimitsFromOneWord
/-! 10b:5, 10b:6. In the version transmitted by Rabbi Shimon ben Yehuda the challenge concerns an additional annual expiation. Removing all restrictions outside would allow that even in a Festival service. Refine the two tests from 10a. Retain the annual limit everywhere, but apply the restriction on kinds of expiation only where the specified altar corners are involved. -/
namespace Talmud.TheCornersOfTheInnerAltar
open Catalog

def paragraph5 : List String := ["אמאי", "דכי", "כתיב", "אחת", "בשעיר", "הנעשה", "בפנים", "כתיב", "אי", "הכי", "דרגלים", "נמי", "נכפרו", "אדיום", "הכפורים", "דכי", "כתיב", "אחת", "בשעיר", "הנעשה", "בפנים", "כתיב"]
def paragraph6 : List String := ["לעולם", "אחת", "משמע", "ליה", "ושאני", "הכא", "דאמר", "קרא", "(שמות", "ל,", "י)", "וכפר", "אהרן", "על", "קרנותיו", "אחת", "בשנה", "קרנותיו", "דמזבח", "הפנימי", "הוא", "דכפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות", "הא", "דחיצון", "אפילו", "שתי", "כפרות"]
def context10bp2 : List String := ["רבי", "שמעון", "בן", "יהודה", "אומר", "משמו", "כו':"]
def context10bp4 : List String := ["מ\"ש", "דרגלים", "דלא", "מכפרי", "אדיום", "הכפורים", "דאמר", "קרא", "(שמות", "ל,", "י)", "אחת", "בשנה", "כפרה", "זו", "לא", "תהא", "אלא", "אחת", "בשנה", "אי", "הכי", "דיום", "הכפורים", "נמי", "לא", "ניכפרו", "אדרגלים", "אחת", "כתיב", "כפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות", "אחת", "לא", "משמע", "ליה"]
def words : List String := paragraph5 ++ paragraph6

open TwoLimitsFromOneWord
def altarLimits (inner repeatedYearly extraTask : Bool) :=
  acceptable repeatedYearly (inner && extraTask)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((context10bp2.drop 0).take 4 = ["רבי", "שמעון", "בן", "יהודה"]) else
  if p = «aaron» then decide ((words.drop 33).take 2 = ["וכפר", "אהרן"]) else
  false

theorem discardingBoth (y t : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     (context10bp4.drop 13).take 7 = ["כפרה", "זו", "לא", "תהא", "אלא", "אחת", "בשנה"] ∧
     (words.drop 8).take 7 = ["אי", "הכי", "דרגלים", "נמי", "נכפרו", "אדיום", "הכפורים"]) ∧
    (altarLimits false y t ≠ true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases t <;> decide

theorem oneLimitChanges (y t : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «aaron» = true ∧
     (context10bp4.drop 13).take 7 = ["כפרה", "זו", "לא", "תהא", "אלא", "אחת", "בשנה"] ∧
     (words.drop 35).take 4 = ["על", "קרנותיו", "אחת", "בשנה"] ∧
     (words.drop 50).take 5 = ["הא", "דחיצון", "אפילו", "שתי", "כפרות"]) ∧
    (altarLimits false y t ≠ altarLimits true y t ↔ y = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases t <;> decide

end Talmud.TheCornersOfTheInnerAltar
