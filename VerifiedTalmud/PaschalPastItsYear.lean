import VerifiedTalmud.Catalog
/-! 11a:20–22. The first flag marks Rabbi Eliezer’s view, the second an animal unfit as a Paschal offering slaughtered in its name. On his view such slaughter disqualifies it. Joseph ben Ḥoni has no catalog entry. Rabbi Yehoshua validates it, as he validates other offerings slaughtered in the name of the Paschal offering. Rabba places their dispute in other offerings slaughtered as a sin offering. -/
namespace Talmud.PaschalPastItsYear
open Catalog

def paragraph20 : List String := ["יוסף", "בן", "חוני", "אומר", "הנשחטין", "כו':", "א\"ר", "יוחנן", "יוסף", "בן", "חוני", "ורבי", "אליעזר", "אמרו", "דבר", "אחד"]
def paragraph21 : List String := ["רבה", "אמר", "באחרים", "לשם", "חטאת", "פליגי"]
def paragraph22 : List String := ["דתניא", "הפסח", "שעברה", "שנתו", "ושחטו", "בזמנו", "לשמו", "וכן", "השוחט", "אחרים", "לשם", "פסח", "בזמנו", "רבי", "אליעזר", "פוסל", "ורבי", "יהושע", "מכשיר"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev valid (followsEliezer slaughteredAsPaschal : Bool) := !(followsEliezer && slaughteredAsPaschal)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["ורבי", "אליעזר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 16).take 2 = ["רבה", "אמר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 38).take 3 = ["ורבי", "יהושע", "מכשיר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 8 = ["יוסף", "בן", "חוני", "ורבי", "אליעזר", "אמרו", "דבר", "אחד"]) ∧
    (valid true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 35).take 6 = ["רבי", "אליעזר", "פוסל", "ורבי", "יהושע", "מכשיר"]) ∧
    (valid false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PaschalPastItsYear
