import VerifiedTalmud.Catalog
/-! 26a:26. The first flag marks that had he known it was wheat bread he would have refrained, the second that he remembers his oath. With both, what he forgot is the object, not the oath. The baraita makes him liable for unawareness of the oath and not of the object; remembering the oath, he is exempt however the object was forgotten. -/
namespace Talmud.WheatBreadOutOfMind
open Catalog

def words : List String := ["ורב", "יוסף", "אמר", "לך", "כיון", "דכי", "ידע", "ליה", "דחטין", "הוא", "פריש", "מיניה", "העלם", "חפץ", "הוא"]

abbrev objectUnaware (wouldRefrain remembersOath : Bool) : Bool := wouldRefrain && remembersOath
abbrev liableOffering (oathForgotten objectForgotten : Bool) : Bool := oathForgotten

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 7 = ["דכי", "ידע", "ליה", "דחטין", "הוא", "פריש", "מיניה"]) ∧
    (objectUnaware true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 3 = ["העלם", "חפץ", "הוא"]) ∧
    (liableOffering false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WheatBreadOutOfMind
