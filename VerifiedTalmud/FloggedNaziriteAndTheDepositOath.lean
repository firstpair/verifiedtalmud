import VerifiedTalmud.Catalog
/-! 37b:7. The first flag says the offender is an impure nazirite, the second that there are witnesses. Flogging needs witnesses, so a nazirite without them is not flogged. The baraita says only that he is not flogged; he still brings the offering though witnesses exist, which refutes Rabba. Rabba is taken to be Rabba bar Naḥmani. -/
namespace Talmud.FloggedNaziriteAndTheDepositOath
open Catalog

def words : List String := ["תא", "שמע", "לא", "אם", "אמרת", "בנזיר", "טמא", "שכן", "לוקה", "תאמר", "בשבועת", "הפקדון", "שאינו", "לוקה", "היכי", "דמי", "אי", "דליכא", "עדים", "אמאי", "לוקה", "אלא", "פשיטא", "דאיכא", "עדים", "וקתני", "תאמר", "בשבועת", "הפקדון", "שאינו", "לוקה", "מלקא", "הוא", "דלא", "לקי", "אבל", "קרבן", "מייתי", "תיובתא", "דרבה", "תיובתא"]

abbrev flogged (impureNazirite witnesses : Bool) : Bool := impureNazirite && witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 38).take 2 = ["תיובתא", "דרבה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 5 = ["אי", "דליכא", "עדים", "אמאי", "לוקה"]) ∧
    (flogged n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 31).take 7 = ["מלקא", "הוא", "דלא", "לקי", "אבל", "קרבן", "מייתי"]) ∧
    (flogged false true = false ∧ flogged true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FloggedNaziriteAndTheDepositOath
