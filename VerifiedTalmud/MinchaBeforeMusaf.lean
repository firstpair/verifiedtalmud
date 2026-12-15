import VerifiedTalmud.Catalog
/-! 91a:4–5. 0 is the frequent item, 1 the other. On Beit Hillel’s view the frequent blessing on the wine comes first. 0 is Minḥa, 1 Musaf. Once its time has come, Minḥa precedes Musaf. -/
namespace Talmud.MinchaBeforeMusaf
open Catalog

def paragraph4 : List String := ["ת\"ש", "ד\"א", "ברכת", "היין", "תדירה", "וברכת", "היום", "אינה", "תדירה", "ותדיר", "ושאינו", "תדיר", "תדיר", "קודם", "אע\"ג", "דברכת", "היום", "קדישה", "אטו", "שבת", "לברכת", "היום", "אהנאי", "לברכת", "היין", "לא", "אהנאי"]
def paragraph5 : List String := ["תא", "שמע", "דאמר", "רבי", "יוחנן", "הלכה", "מתפלל", "אדם", "של", "מנחה", "ואח\"כ", "של", "מוספין", "אטו", "שבת", "לתפלת", "מוספין", "אהנאי", "לתפלת", "מנחה", "לא", "אהנאי"]

def words : List String := paragraph4 ++ paragraph5
abbrev firstPrayer (minchaTimeArrived : Bool) : Nat := if minchaTimeArrived then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 3 = ["דאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 5 = ["ותדיר", "ושאינו", "תדיר", "תדיר", "קודם"]) ∧
    (firstPrayer true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 8 = ["הלכה", "מתפלל", "אדם", "של", "מנחה", "ואח\"כ", "של", "מוספין"]) ∧
    (firstPrayer true = 0 ∧ firstPrayer false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinchaBeforeMusaf
