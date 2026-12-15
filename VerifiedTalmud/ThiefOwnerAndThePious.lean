import VerifiedTalmud.Catalog
/-! 68b:13–14. Rabbi Yoḥanan says the thief cannot because the item is not his, and the owner cannot because it is not in his possession. The flags mark ownership and possession. The pious set aside coins and declare that whatever is picked will be desacralized onto them; what was picked is redeemed only by such a declaration. -/
namespace Talmud.ThiefOwnerAndThePious
open Catalog

def paragraph13 : List String := ["ומי", "קדוש", "והאמר", "ר'", "יוחנן", "גזל", "ולא", "נתייאשו", "הבעלים", "שניהן", "אינן", "יכולין", "להקדיש", "זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו", "אמרי", "הוא", "דאמר", "כצנועין"]
def paragraph14 : List String := ["דתנן", "הצנועין", "מניחין", "את", "המעות", "ואומרים", "כל", "הנלקט", "מזה", "יהא", "מחולל", "על", "המעות", "האלו"]

def words : List String := paragraph13 ++ paragraph14
abbrev canConsecrate (owns possesses : Bool) : Bool := owns && possesses
abbrev desacralized (declared picked : Bool) : Bool := declared && picked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 8 = ["זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו"]) ∧
    (canConsecrate true false = false ∧ canConsecrate false true = false ∧ canConsecrate true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 4 = ["הצנועין", "מניחין", "את", "המעות"]) ∧
    (desacralized true true = true ∧ desacralized false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThiefOwnerAndThePious
