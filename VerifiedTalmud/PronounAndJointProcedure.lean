import VerifiedTalmud.Catalog
/-! 73a:5, 73a:6, 73a:7. Take the alternatives in the question as literal exclusivity or no numerical restriction from this word. Compare only positive group sizes. In Ravina’s comparison model the concern about encouragement by a companion as a procedural reason independent of the wording. A rule based on the observed result alone cannot distinguish these explanations. If the pronoun mandates individual treatment, the exclusion remains in a setting without the concern about companions. Its application to annulment still requires accepting the proposed analogy. -/
namespace Talmud.PronounAndJointProcedure
open Catalog

def paragraph5 : List String := ["איבעיא", "להו", "בעל", "מהו", "שיפר", "לשתי", "נשיו", "בבת", "אחת", "אותה", "דוקא", "או", "לאו", "דוקא"]
def paragraph6 : List String := ["אמר", "רבינא", "ת\"ש", "אין", "משקין", "שתי", "סוטות", "כאחת", "מפני", "שלבה", "גס", "בחבירתה"]
def paragraph7 : List String := ["ר'", "יהודה", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "שנאמ'", "(במדבר", "ה,", "כד)", "והשקה", "אותה", "לבדה:"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7

def forbidPair (singular encouragement : Bool) := singular || encouragement
def countOK (singular : Bool) (n : Nat) : Prop := singular = false ∨ n ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 14).take 2 = ["אמר", "רבינא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 2 = ["יהודה", "אומר"]) else
  false

theorem question (n : Nat) :
    ((words.drop 2).take 12 = ["בעל", "מהו", "שיפר", "לשתי", "נשיו", "בבת", "אחת", "אותה", "דוקא", "או", "לאו", "דוקא"]) ∧
    (0 < n → ((countOK false n ∧ ¬countOK true n) ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [countOK] <;> omega

theorem procedure (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 17).take 9 = ["אין", "משקין", "שתי", "סוטות", "כאחת", "מפני", "שלבה", "גס", "בחבירתה"]) ∧
    (forbidPair s true = forbidPair true false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem singular (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 3 = ["והשקה", "אותה", "לבדה:"]) ∧
    (forbidPair true c ≠ forbidPair false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PronounAndJointProcedure
