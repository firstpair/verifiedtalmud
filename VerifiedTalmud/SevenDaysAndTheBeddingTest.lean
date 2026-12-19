import VerifiedTalmud.Catalog
/-! 8a:18. The continuation gives a counterexample. The woman who observes a day for a day has the relevant impurity effect with a shorter count. Keep the common bedding status fixed. The partial-discharge reading provides the seven-day count for the man with two sightings, something the common status alone did not determine. -/
namespace Talmud.SevenDaysAndTheBeddingTest
open Catalog

def words : List String := ["והלא", "דין", "הוא", "אם", "מטמא", "משכב", "ומושב", "לא", "יהא", "טעון", "ספירת", "שבעה"]

def context8bp1 : List String := ["שומרת", "יום", "כנגד", "יום", "תוכיח", "שמטמאה", "משכב", "ומושב", "ואינה", "טעונה", "ספירת", "שבעה"]
def context8bp2 : List String := ["ואף", "אתה", "אל", "תתמה", "על", "זה", "שאע\"פ", "שמטמא", "משכב", "ומושב", "לא", "יהא", "טעון", "ספירת", "שבעה", "תלמוד", "לומר", "מזובו", "וספר", "מקצת", "זובו", "וספר", "לימד", "על", "זב", "בעל", "שתי", "ראיות", "שטעון", "ספירת", "שבעה"]
inductive Subject where
  | dayForDay | twoDischarges
  deriving DecidableEq
def days : Subject → Nat
  | .dayForDay => 1
  | .twoDischarges => 7
def bedding (_ : Subject) := true

theorem textualCase  :
    ((words.drop 0).take 12 = ["והלא", "דין", "הוא", "אם", "מטמא", "משכב", "ומושב", "לא", "יהא", "טעון", "ספירת", "שבעה"]) ∧
    (((context8bp1.drop 0).take 12 = ["שומרת", "יום", "כנגד", "יום", "תוכיח", "שמטמאה", "משכב", "ומושב", "ואינה", "טעונה", "ספירת", "שבעה"]) ∧ (¬ (∀ s, bedding s = true → days s = 7))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := h .dayForDay rfl
  nomatch bad

theorem consequence (s : Subject) :
    ((words.drop 9).take 3 = ["טעון", "ספירת", "שבעה"]) ∧
    (((context8bp1.drop 0).take 12 = ["שומרת", "יום", "כנגד", "יום", "תוכיח", "שמטמאה", "משכב", "ומושב", "ואינה", "טעונה", "ספירת", "שבעה"] ∧ (context8bp2.drop 17).take 14 = ["מזובו", "וספר", "מקצת", "זובו", "וספר", "לימד", "על", "זב", "בעל", "שתי", "ראיות", "שטעון", "ספירת", "שבעה"]) ∧ (bedding s = true ∧ (days s = 7 ↔ s = .twoDischarges))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SevenDaysAndTheBeddingTest
