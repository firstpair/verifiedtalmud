import VerifiedTalmud.Catalog
/-! 54a:6–7. The first flag marks a companion, the second Torah study, which serves as an escort. Pains are numbered: head 0, throat 1, innards 2, bones 3 and the whole body 4, each with its verse. -/
namespace Talmud.TorahAsAnEscort
open Catalog

def paragraph6 : List String := ["א\"ר", "יהושע", "בן", "לוי", "המהלך", "בדרך", "ואין", "עמו", "לוייה", "יעסוק", "בתורה", "שנאמר", "(משלי", "א,", "ט)", "כי", "לוית", "חן", "הם"]
def paragraph7 : List String := ["חש", "בראשו", "יעסוק", "בתורה", "שנאמר", "כי", "לוית", "חן", "הם", "לראשך", "חש", "בגרונו", "יעסוק", "בתורה", "שנאמר", "וענקים", "לגרגרותיך", "חש", "במעיו", "יעסוק", "בתורה", "שנאמר", "רפאות", "תהי", "לשרך", "חש", "בעצמותיו", "יעסוק", "בתורה", "שנאמר", "ושקוי", "לעצמותיך", "חש", "בכל", "גופו", "יעסוק", "בתורה", "שנאמר", "ולכל", "בשרו", "מרפא"]

def words : List String := paragraph6 ++ paragraph7
abbrev escorted (companion studies : Bool) := companion || studies
abbrev heals (pain : Nat) (studies : Bool) : Bool := studies && pain ≤ 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 4).take 7 = ["המהלך", "בדרך", "ואין", "עמו", "לוייה", "יעסוק", "בתורה"]) ∧
    (escorted false true = true ∧ escorted false false = false ∧ escorted true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 19).take 4 = ["חש", "בראשו", "יעסוק", "בתורה"] ∧
     (words.drop 51).take 5 = ["חש", "בכל", "גופו", "יעסוק", "בתורה"]) ∧
    (heals 0 true = true ∧ heals 4 true = true ∧ heals 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahAsAnEscort
