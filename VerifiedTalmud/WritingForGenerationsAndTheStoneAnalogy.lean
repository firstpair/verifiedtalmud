import VerifiedTalmud.Catalog
/-! 34a:11–13. Both competing analogies invoke writing. At this stage neither comparator is eliminated. The stone inscription was exceptional. The baraita favors writing practiced across generations and cites Baruch’s account in Jeremiah. -/
namespace Talmud.WritingForGenerationsAndTheStoneAnalogy
open Catalog

def paragraph11 : List String := ["ת\"ר", "וכתבתם", "יכול", "יכתבנה", "על", "האבנים", "נאמר", "כאן", "כתיבה", "ונאמר", "להלן", "כתיבה", "מה", "להלן", "על", "הספר", "אף", "כאן", "על", "הספר"]
def paragraph12 : List String := ["או", "כלך", "לדרך", "זו", "נאמר", "כאן", "כתיבה", "ונאמר", "להלן", "כתיבה", "מה", "להלן", "על", "האבנים", "אף", "כאן", "על", "האבנים"]
def paragraph13 : List String := ["נראה", "למי", "דומה", "דנין", "כתיבה", "הנוהגת", "לדורות", "מכתיבה", "הנוהגת", "לדורות", "ואין", "דנין", "כתיבה", "הנוהגת", "לדורות", "מכתיבה", "שאינה", "נוהגת", "לדורות", "וכמו", "שנאמר", "להלן", "(ירמיהו", "לו,", "יח)", "ויאמר", "להם", "ברוך", "מפיו", "יקרא", "אלי", "את", "הדברים", "האלה", "ואני", "כותב", "על", "הספר", "בדיו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
inductive Medium where | scroll | stone deriving DecidableEq
open Medium
abbrev comparable (requireDuration : Bool) (m : Medium) := requireDuration = false ∨ m = scroll

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 60).take 1 = ["(ירמיהו"]) else
  if p = «barukh-ben-neriah» then decide ((words.drop 65).take 1 = ["ברוך"]) else
  false

theorem textualCase  :
    (inPassage «jeremiah» = true ∧
     inPassage «barukh-ben-neriah» = true ∧
     (words.drop 12).take 8 = ["מה", "להלן", "על", "הספר", "אף", "כאן", "על", "הספר"] ∧
     (words.drop 30).take 8 = ["מה", "להלן", "על", "האבנים", "אף", "כאן", "על", "האבנים"]) ∧
    (comparable false scroll ∧ comparable false stone) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Medium) :
    (inPassage «jeremiah» = true ∧
     inPassage «barukh-ben-neriah» = true ∧
     (words.drop 41).take 7 = ["דנין", "כתיבה", "הנוהגת", "לדורות", "מכתיבה", "הנוהגת", "לדורות"] ∧
     (words.drop 60).take 6 = ["(ירמיהו", "לו,", "יח)", "ויאמר", "להם", "ברוך"] ∧
     (words.drop 72).take 5 = ["ואני", "כותב", "על", "הספר", "בדיו"]) ∧
    (comparable true m ↔ m = scroll) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WritingForGenerationsAndTheStoneAnalogy
