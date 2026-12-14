import VerifiedTalmud.Catalog
/-! 56a:7. The first flag marks that Uriah rebelled against the king, the second that the Sanhedrin judged him. He deserved death but was not judged. The first flag marks that she was divorced, the second that she was taken after it. The conditional divorce given by soldiers of David’s house, stated earlier on this page, is assumed. David is addressed but not named in this paragraph. -/
namespace Talmud.RetroactiveDivorceOfBathsheba
open Catalog

def words : List String := ["(שמואל", "ב", "יב,", "ט)", "את", "אוריה", "החתי", "הכית", "בחרב", "שהיה", "לך", "לדונו", "בסנהדרין", "ולא", "דנת", "ואת", "אשתו", "לקחת", "לך", "לאשה", "ליקוחין", "יש", "לך", "בה"]

abbrev properExecution (rebel judgedBySanhedrin : Bool) := rebel && judgedBySanhedrin
abbrev takingValid (divorced takenAfter : Bool) := divorced && takenAfter

def inPassage (p : Person) : Bool :=
  if p = «uriah-the-hittite» then decide ((words.drop 4).take 3 = ["את", "אוריה", "החתי"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «uriah-the-hittite» = true ∧
     (words.drop 9).take 6 = ["שהיה", "לך", "לדונו", "בסנהדרין", "ולא", "דנת"]) ∧
    (properExecution true j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (t : Bool) :
    (inPassage «uriah-the-hittite» = true ∧
     (words.drop 20).take 4 = ["ליקוחין", "יש", "לך", "בה"]) ∧
    (takingValid true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RetroactiveDivorceOfBathsheba
