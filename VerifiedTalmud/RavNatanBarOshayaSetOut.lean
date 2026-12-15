import VerifiedTalmud.Catalog
/-! 52b:1–2. The Gemara first suggests he followed Rav Yosef, as read according to Rabbi Yosei bar Yehuda; anyone the model marks as part of that proposal is one of the two. No, he may have followed Rabba, as read according to Rabbi Yehuda (written as an abbreviation and not named in Lean); anyone the model marks as the alternative is Rabba. -/
namespace Talmud.RavNatanBarOshayaSetOut
open Catalog

def paragraph1 : List String := ["כמאן", "כרב", "יוסף", "ואליבא", "דר'", "יוסי", "בר", "יהודה"]
def paragraph2 : List String := ["לא", "כרבה", "ואליבא", "דר'", "יהודה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev firstProposal (p : Person) : Bool := decide (p = «rav-yosef-b-chiyya» ∨ p = «rabbi-yose-b-yehudah»)
abbrev secondProposal (p : Person) : Bool := decide (p = «rabbah-b-nachmani»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["כרב", "יוסף"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 5).take 3 = ["יוסי", "בר", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 1 = ["כרבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 4 = ["כמאן", "כרב", "יוסף", "ואליבא"]) ∧
    (∀ p : Person, firstProposal p = true → p = «rav-yosef-b-chiyya» ∨ p = «rabbi-yose-b-yehudah») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 3 = ["לא", "כרבה", "ואליבא"]) ∧
    (∀ p : Person, secondProposal p = true → p = «rabbah-b-nachmani») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavNatanBarOshayaSetOut
