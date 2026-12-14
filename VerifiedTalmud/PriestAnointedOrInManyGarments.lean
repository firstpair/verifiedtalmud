import VerifiedTalmud.Catalog
/-! 9b:10. The flags select Rabbi Meir’s view and say whether the priest was anointed with oil and whether he was consecrated by additional garments. The anointed priest brings the bull on any view. From the definite article in “the anointed priest” Rabbi Meir includes the priest of many garments as well. -/
namespace Talmud.PriestAnointedOrInManyGarments
open Catalog

def words : List String := ["מ\"ט", "דר\"מ", "דתניא", "(ויקרא", "ד,", "ג)", "משיח", "אין", "לי", "אלא", "משוח", "בשמן", "המשחה", "מרובה", "בגדים", "מנין", "ת\"ל", "המשיח"]

abbrev bringsBull (meirView anointed manyGarments : Bool) := anointed || (meirView && manyGarments)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["מ\"ט", "דר\"מ", "דתניא"]) else
  false

theorem textualCase (m g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["משיח", "אין", "לי", "אלא", "משוח", "בשמן", "המשחה"]) ∧
    (bringsBull m true g = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

theorem consequence (m a g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 5 = ["מרובה", "בגדים", "מנין", "ת\"ל", "המשיח"]) ∧
    (bringsBull m a g = true ↔ a = true ∨ (m = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> cases g <;> decide

end Talmud.PriestAnointedOrInManyGarments
