import VerifiedTalmud.Catalog
/-! 16b:15–16. The first flag marks the opinion of Tutai, the second that the slave owes a creditor. Without Tutai’s rule a creditor could claim the gift, so the clause is not obvious. Tutai rules that the gift goes to the slave and not to his creditor. Tutai has no catalog entry and is not named in the people list. -/
namespace Talmud.SeveranceGiftNotForTheCreditor
open Catalog

def paragraph15 : List String := ["אלא", "ענק", "ע\"ע", "לעצמו", "פשיטא", "אלא", "למאן", "אמר", "רב", "יוסף", "יו\"ד", "קרת", "קא", "חזינא", "הכא"]
def paragraph16 : List String := ["אביי", "אמר", "הכי", "אמר", "רב", "ששת", "הא", "מני", "תוטאי", "הוא", "דתניא", "תוטאי", "אומר", "לו", "ולא", "לבעל", "חובו"]

def words : List String := paragraph15 ++ paragraph16
abbrev creditorTakes (tutaiView owesDebt : Bool) := !tutaiView && owesDebt

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 15).take 2 = ["אביי", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 19).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 5 = ["אלא", "למאן", "אמר", "רב", "יוסף"]) ∧
    (creditorTakes false true = true ∧ creditorTakes t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 6 = ["תוטאי", "אומר", "לו", "ולא", "לבעל", "חובו"]) ∧
    (creditorTakes true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SeveranceGiftNotForTheCreditor
