import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:4, 36a:8, 36a:22. If the earlier subject ends before the new prohibition, the proposed restriction on those addressed cannot be carried over by continuity alone. It then depends on the additional textual link. Combine the preceding extension of the number of violations with the reverse transfer of the condition concerning a death. The resulting count separates the two motives exactly for positive numbers of patches. Take the stated restriction to Aaron’s sons for this service as the premise. A rule for presenting reaches receiving through the cited identification, whose effect can be tested independently of membership in the group. -/
namespace Talmud.HowFarDoesThePriestlyTextExtend
open Catalog

def paragraph4 : List String := ["אי", "לאו", "ג\"ש", "הוה", "אמינא", "הפסיק", "הענין"]
def paragraph8 : List String := ["ומה", "להלן", "על", "מת", "אף", "כאן", "על", "מת", "א\"כ", "נכתוב", "קרא", "קרח", "מאי", "קרחה", "שמעת", "מינה", "תרתי"]
def paragraph22 : List String := ["הקבלות", "דכתיב", "(ויקרא", "א,", "ה)", "והקריבו", "בני", "אהרן", "ואמר", "מר"]
def context36ap2 : List String := ["אביי", "אמר", "היינו", "טעמא", "דאיסי", "דגמר", "קרחה", "קרחה", "מבני", "אהרן", "מה", "להלן", "נשים", "פטורות", "אף", "כאן", "נשים", "פטורות"]
def context36ap3 : List String := ["ואי", "סבירא", "לן", "דכי", "כתיב", "קרא", "בכולי", "עניינא", "הוא", "דכתיב", "נשתוק", "קרא", "מיניה", "ותיתי", "בק\"ו", "ואנא", "אמינא", "ומה", "כהנים", "שריבה", "בהם", "הכתוב", "מצות", "יתירות", "בני", "אהרן", "ולא", "בנות", "אהרן", "ישראל", "לא", "כ\"ש"]
def context36ap7 : List String := ["ואין", "לי", "אלא", "כהנים", "שריבה", "בהם", "הכתוב", "מצות", "יתירות", "ישראל", "מנלן", "נאמר", "כאן", "קרחה", "ונאמר", "להלן", "קרחה", "מה", "כאן", "חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים", "אף", "להלן", "חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים"]
def context36bp1 : List String := ["והקריבו", "זו", "קבלת", "הדם:"]
def words : List String := paragraph4 ++ paragraph8 ++ paragraph22

def transferred (continuous analogy : Bool) := continuous || analogy
def count (forDead : Bool) (patches : Nat) := if forDead then patches else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context36ap2.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «issi-on-baldness» then decide ((context36ap2.drop 4).take 1 = ["דאיסי"]) else
  if p = «aaron» then decide ((words.drop 30).take 2 = ["בני", "אהרן"]) else
  false

theorem subjectChange (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «issi-on-baldness» = true ∧
     (context36ap3.drop 24).take 5 = ["בני", "אהרן", "ולא", "בנות", "אהרן"] ∧
     (words.drop 0).take 7 = ["אי", "לאו", "ג\"ש", "הוה", "אמינא", "הפסיק", "הענין"]) ∧
    (transferred c true ≠ transferred c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem directions (n : Nat) :
    ((context36ap7.drop 19).take 10 = ["חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים"] ∧
     (words.drop 7).take 8 = ["ומה", "להלן", "על", "מת", "אף", "כאן", "על", "מת"] ∧
     (words.drop 19).take 5 = ["מאי", "קרחה", "שמעת", "מינה", "תרתי"]) ∧
    (count true (n+1) = count true n + 1 ∧ (count true n ≠ count false n ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  simp [count] <;> omega

theorem receiving (son identifies : Bool) :
    (inPassage «aaron» = true ∧
     (context36bp1.drop 0).take 4 = ["והקריבו", "זו", "קבלת", "הדם:"] ∧
     (words.drop 24).take 2 = ["הקבלות", "דכתיב"] ∧
     (words.drop 29).take 5 = ["והקריבו", "בני", "אהרן", "ואמר", "מר"]) ∧
    ((son && identifies) ≠ (son && false) ↔ son = true ∧ identifies = true) := by
  refine ⟨by decide, ?_⟩
  cases son <;> cases identifies <;> decide

end Talmud.HowFarDoesThePriestlyTextExtend
