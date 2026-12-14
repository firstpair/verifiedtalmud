import VerifiedTalmud.Catalog
/-! 101a:5–6. The flags mark eating in the place of the recitation and tasting something after it. Abaye reports his teacher’s practice; the teacher is taken as Rabba bar Naḥmani. -/
namespace Talmud.KiddushWhereOneEats
open Catalog

def paragraph5 : List String := ["ואף", "רב", "הונא", "סבר", "אין", "קידוש", "אלא", "במקום", "סעודה", "דרב", "הונא", "קדיש", "ואיתעקרא", "ליה", "שרגא", "ועיילי", "ליה", "למניה", "לבי", "גנניה", "דרבה", "בריה", "דהוה", "שרגא", "וקדיש", "וטעים", "מידי", "אלמא", "קסבר", "אין", "קידוש", "אלא", "במקום", "סעודה"]
def paragraph6 : List String := ["ואף", "רבה", "סבר", "אין", "קידוש", "אלא", "במקום", "סעודה", "דאמר", "אביי", "כי", "הוינא", "בי", "מר", "כי", "הוה", "מקדש", "אמר", "לן", "טעימו", "מידי", "דילמא", "אדאזליתו", "לאושפיזא", "מתעקרא", "לכו", "שרגא", "ולא", "מקדש", "לכו", "בבית", "אכילה", "ובקידושא", "דהכא", "לא", "נפקיתו", "דאין", "קידוש", "אלא", "במקום", "סעודה"]

def words : List String := paragraph5 ++ paragraph6
abbrev fulfilled (ateWhereRecited tasted : Bool) := ateWhereRecited && tasted

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 35).take 2 = ["רבה", "סבר"]) else
  if p = «abaye» then decide ((words.drop 43).take 1 = ["אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 3 = ["וקדיש", "וטעים", "מידי"]) ∧
    (fulfilled true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 66).take 9 = ["ובקידושא", "דהכא", "לא", "נפקיתו", "דאין", "קידוש", "אלא", "במקום", "סעודה"]) ∧
    (fulfilled false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.KiddushWhereOneEats
