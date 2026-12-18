import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 39b:9–11. The flags mark a sinful thought and that it concerned idolatry. A bad thought is not joined to a deed, except for idolatry. The flags mark that he is on a mitzva errand and that he is returning. Rabbi Elazar’s protection holds on the way out; the son fell on his return. -/
namespace Talmud.MessengersOfAMitzvaOnTheirWay
open Catalog

def paragraph9 : List String := ["ודלמא", "לאו", "הכי", "הוה", "ר'", "יעקב", "מעשה", "חזא", "ודלמא", "מהרהר", "בעבירה", "הוה", "מחשבה", "רעה", "אין", "הקב\"ה", "מצרפה", "למעשה"]
def paragraph10 : List String := ["ודלמא", "מהרהר", "בעבודת", "כוכבים", "הוה", "וכתיב", "(יחזקאל", "יד,", "ה)", "למען", "תפוש", "את", "בית", "ישראל", "בלבם", "איהו", "נמי", "הכי", "קאמר", "אי", "סלקא", "דעתך", "שכר", "מצוה", "בהאי", "עלמא", "אמאי", "לא", "אגין", "מצות", "עליה", "כי", "היכי", "דלא", "ליתי", "לידי", "הרהור"]
def paragraph11 : List String := ["והא", "א\"ר", "אלעזר", "שלוחי", "מצוה", "אין", "נזוקין", "התם", "בהליכתן", "שאני"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev punishedForThought (evilThought idolatry : Bool) : Bool := evilThought && idolatry
abbrev shielded (onMitzva returning : Bool) : Bool := onMitzva && !returning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 57).take 1 = ["אלעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-grandson-of-aher» then decide ((paragraph9.drop 4).take 2 = ["ר'", "יעקב"]) else
  if p = «ezekiel» then decide ((paragraph10.drop 6).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (e i : Bool) :
    (participant «rabbi-yaakov-grandson-of-aher» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 6 = ["מחשבה", "רעה", "אין", "הקב\"ה", "מצרפה", "למעשה"]) ∧
    (punishedForThought e i = true → i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

theorem consequence (m : Bool) :
    (participant «rabbi-yaakov-grandson-of-aher» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 62).take 3 = ["התם", "בהליכתן", "שאני"]) ∧
    (shielded m true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MessengersOfAMitzvaOnTheirWay
