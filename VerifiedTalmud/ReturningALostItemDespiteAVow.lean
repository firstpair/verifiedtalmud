import VerifiedTalmud.Catalog
/-! 33b:7. The first flag says the owner’s property is forbidden to the one returning it, the second is the second view. On that view he returns it even then. The first flag says the finder would gain the peruta Rav Yosef spoke of, the second that such a case is common. It is not common, so it raises no concern. -/
namespace Talmud.ReturningALostItemDespiteAVow
open Catalog

def words : List String := ["וחד", "אמר", "אפילו", "נכסי", "בעל", "אבידה", "אסורין", "על", "מחזיר", "מהדר", "ליה", "ומשום", "פרוטה", "דרב", "יוסף", "לא", "שכיח"]

abbrev returns (ownerPropertyForbidden secondView : Bool) : Bool := !ownerPropertyForbidden || secondView
abbrev concern (perutaGain common : Bool) : Bool := perutaGain && common

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 13).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (f v : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 11 = ["וחד", "אמר", "אפילו", "נכסי", "בעל", "אבידה", "אסורין", "על", "מחזיר", "מהדר", "ליה"]) ∧
    (returns f true = true ∧ returns false v = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases v <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 6 = ["ומשום", "פרוטה", "דרב", "יוסף", "לא", "שכיח"]) ∧
    (concern p false = false ∧ concern true c = c) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.ReturningALostItemDespiteAVow
