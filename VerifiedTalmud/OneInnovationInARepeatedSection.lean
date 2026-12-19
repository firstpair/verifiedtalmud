import VerifiedTalmud.Catalog
/-! 10a:10. The school of Rabbi Yishmael allows repetition of an entire section for one innovation. Test a candidate lying outside all three directions. The name identifies the school in the attribution. Treat these four alternatives as exhaustive for the test. A forced inference requires ruling out novelty in every other place. -/
namespace Talmud.OneInnovationInARepeatedSection
open Catalog

def words : List String := ["ואידך", "שמאלית", "ויד", "ורגל", "ימנית", "דעני", "למאי", "אתא", "לכדתנא", "דבי", "ר'", "ישמעאל", "כל", "פרשה", "שנאמרה", "ונשנית", "לא", "נשנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]

def repeats (leftHand rightHand rightFoot other : Bool) := leftHand || rightHand || rightFoot || other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem textualCase (other : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 1).take 7 = ["שמאלית", "ויד", "ורגל", "ימנית", "דעני", "למאי", "אתא"] ∧
     (words.drop 8).take 4 = ["לכדתנא", "דבי", "ר'", "ישמעאל"]) ∧
    (repeats false false false other = true ↔ other = true) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence (hand foot other : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 11 = ["כל", "פרשה", "שנאמרה", "ונשנית", "לא", "נשנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]) ∧
    ((∀ left : Bool, repeats left hand foot other = true → left = true) ↔ hand = false ∧ foot = false ∧ other = false) := by
  refine ⟨by decide, ?_⟩
  cases hand <;> cases foot <;> cases other <;> decide

end Talmud.OneInnovationInARepeatedSection
