import VerifiedTalmud.Catalog
/-! 68b:8, 68b:9, 68b:10. Following the comparison with Rabbi Shimon’s reasoning, represent the prescribed sequence as a prerequisite. Its completion can change effectiveness only when other requirements hold. Use applicability of the marriage clause as the criterion for reading the child clause with respect to the father here. Other causes of disability are outside the model. On the next side Rabbi Yosei HaGelili follows the freed mother, while the Rabbis uphold the reservation. The following clarification associates the verse with the former reading. Model only the contested emancipation. -/
namespace Talmud.WhatTheAdditionalVerseExplains
open Catalog

def paragraph8 : List String := ["א\"ק", "(דברים", "כא,", "יג)", "ואחר", "כן", "תבוא", "אליה", "ובעלתה", "וגו'", "מכלל", "דמעיקרא", "לא", "תפסי", "בה", "קידושין"]
def paragraph9 : List String := ["אשכחן", "דלא", "תפסי", "בה", "קידושין", "ולדה", "כמותה", "מנלן", "אמר", "קרא", "(דברים", "כא,", "טו)", "כי", "תהיין", "לאיש", "וילדו", "לו", "כל", "היכא", "דקרינן", "ביה", "כי", "תהיינה", "קרינן", "ביה", "וילדו", "לו", "וכל", "היכא", "דלא", "קרינן", "ביה", "כי", "תהיינה", "לא", "קרינן", "ביה", "וילדו", "לו"]
def paragraph10 : List String := ["אי", "הכי", "שפחה", "נמי", "אין", "הכי", "נמי", "אלא", "האשה", "וילדיה", "תהיה", "לאדוניה", "למה", "לי", "לכדתניא"]
def context68bp7 : List String := ["הניחא", "לר\"ש", "דדריש", "טעמא", "דקרא", "אלא", "לרבנן", "מ\"ט"]
def context69ap1 : List String := ["האומר", "לשפחתו", "הרי", "את", "בת", "חורין", "וולדך", "עבד", "הולד", "כמותה", "דברי", "ר'", "יוסי", "הגלילי", "וחכ\"א", "דבריו", "קיימים", "משום", "שנאמר", "(שמות", "כא,", "ד)", "האשה", "וילדיה", "תהיה", "לאדוניה"]
def context69ap2 : List String := ["מאי", "תלמודא", "אמר", "רבא", "אדרבי", "יוסי", "הגלילי"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10

def effective (after otherwiseValid : Bool) := after && otherwiseValid
def credited (marriage : Bool) := marriage
def childFreed (followsMother freesMother retainsChild : Bool) :=
  freesMother && (followsMother || !retainsChild)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context68bp7.drop 1).take 4 = ["לר\"ש", "דדריש", "טעמא", "דקרא"]) else
  if p = «rabbi-yose-hagelili» then decide ((context69ap1.drop 12).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem priorStage (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 5 = ["ואחר", "כן", "תבוא", "אליה", "ובעלתה"] ∧
     (words.drop 10).take 6 = ["מכלל", "דמעיקרא", "לא", "תפסי", "בה", "קידושין"]) ∧
    (effective true v ≠ effective false v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem parallel (a v : Bool) :
    ((words.drop 34).take 10 = ["כל", "היכא", "דקרינן", "ביה", "כי", "תהיינה", "קרינן", "ביה", "וילדו", "לו"] ∧
     (words.drop 51).take 5 = ["לא", "קרינן", "ביה", "וילדו", "לו"]) ∧
    (credited (effective a v) = false ↔ a = false ∨ v = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

theorem reservation (m r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (context69ap1.drop 2).take 6 = ["הרי", "את", "בת", "חורין", "וולדך", "עבד"] ∧
     (context69ap1.drop 14).take 3 = ["וחכ\"א", "דבריו", "קיימים"] ∧
     (context69ap2.drop 2).take 5 = ["אמר", "רבא", "אדרבי", "יוסי", "הגלילי"] ∧
     (words.drop 56).take 7 = ["אי", "הכי", "שפחה", "נמי", "אין", "הכי", "נמי"] ∧
     (words.drop 64).take 7 = ["האשה", "וילדיה", "תהיה", "לאדוניה", "למה", "לי", "לכדתניא"]) ∧
    (childFreed true m r ≠ childFreed false m r ↔ m = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.WhatTheAdditionalVerseExplains
