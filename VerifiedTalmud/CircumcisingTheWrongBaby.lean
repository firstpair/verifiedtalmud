import VerifiedTalmud.Catalog
/-! 137a:9–10. He learns from idolatry, where an unwitting act is liable whatever the intent. The flags mark an unwitting act, an intended mitzva and Rabbi Yehoshua’s view. The idolater intended no mitzva; here the error arose while performing one. -/
namespace Talmud.CircumcisingTheWrongBaby
open Catalog

def paragraph9 : List String := ["ושניהם", "לא", "למדוה", "אלא", "מעבודת", "כוכבים", "ר'", "אליעזר", "סבר", "כעבודת", "כוכבים", "מה", "עבודת", "כוכבים", "אמר", "רחמנא", "לא", "תעביד", "וכי", "עביד", "מיחייב", "ה\"נ", "לא", "שנא"]
def paragraph10 : List String := ["ורבי", "יהושע", "התם", "דלאו", "מצוה", "הכא", "מצוה"]

def words : List String := paragraph9 ++ paragraph10
abbrev sinOffering (unwitting forMitzva yehoshuaView : Bool) := unwitting && !(forMitzva && yehoshuaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["ר'", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 24).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 5 = ["ר'", "אליעזר", "סבר", "כעבודת", "כוכבים"]) ∧
    (sinOffering true m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 5 = ["התם", "דלאו", "מצוה", "הכא", "מצוה"]) ∧
    (sinOffering true true true = false ∧ sinOffering true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisingTheWrongBaby
