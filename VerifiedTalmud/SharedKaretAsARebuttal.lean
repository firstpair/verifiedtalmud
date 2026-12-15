import VerifiedTalmud.Catalog
/-! 10b:6–7. Following Rabbi Yehoshua’s reply, test the suggested common denominator. The flags represent a connection to karet. Both the sin and Paschal offerings have such a connection, though for different reasons. -/
namespace Talmud.SharedKaretAsARebuttal
open Catalog

def paragraph6 : List String := ["אמר", "מר", "אמר", "לו", "ר'", "יהושע", "חוזרני", "חלילה", "ולמיהדר", "דינא", "ולייתי", "במה", "הצד"]
def paragraph7 : List String := ["משום", "דאיכא", "למיפרך", "מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "כרת"]

def words : List String := paragraph6 ++ paragraph7
abbrev rebut (sin paschal target : Bool) := sin && paschal && !target

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 2).take 6 = ["אמר", "לו", "ר'", "יהושע", "חוזרני", "חלילה"] ∧
     (words.drop 8).take 5 = ["ולמיהדר", "דינא", "ולייתי", "במה", "הצד"]) ∧
    (rebut a (!a) t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 9 = ["מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "כרת"]) ∧
    (rebut true true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SharedKaretAsARebuttal
