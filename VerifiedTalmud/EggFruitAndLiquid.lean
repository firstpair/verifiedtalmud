import VerifiedTalmud.Catalog
/-! 3a:5–7. The flags record whether the comparison follows Rav Yosef, whether the item is a food, and whether it was absorbed inside its source. Rav Yosef compares by food: fruit (food, exposed) is comparable and liquid (not food, absorbed) is not. Rabbi Yitzḥak is not linked because the catalog entry for that name is the tanna. The same definition read the other way: on Rabbi Yitzḥak’s view the egg and liquids are both absorbed, while fruit stands exposed, so the comparison flips. Rabbi Yoḥanan is cited next for the decree about liquid that oozed, following Rabbi Yehuda. -/
namespace Talmud.EggFruitAndLiquid
open Catalog

def paragraph5 : List String := ["אלא", "רב", "יוסף", "מאי", "טעמא", "לא", "אמר", "כרבי", "יצחק", "אמר", "לך", "ביצה", "אוכלא", "ופירות", "אוכלא", "לאפוקי", "משקין", "דלאו", "אוכלא"]
def paragraph6 : List String := ["ורבי", "יצחק", "מאי", "טעמא", "לא", "אמר", "כרב", "יוסף", "אמר", "לך", "ביצה", "בלועה", "ומשקין", "בלועין", "לאפוקי", "פירות", "דמגלו", "וקיימו"]
def paragraph7 : List String := ["ואף", "רבי", "יוחנן", "סבר", "גזרה", "משום", "משקין", "שזבו", "דרבי", "יוחנן", "רמי", "דרבי", "יהודה", "אדרבי", "יהודה", "ומשני"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev comparable (yosefView isFood isAbsorbed : Bool) : Bool := if yosefView then isFood else isAbsorbed

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["ביצה", "אוכלא", "ופירות", "אוכלא", "לאפוקי", "משקין", "דלאו", "אוכלא"]) ∧
    (comparable true true false = true ∧ comparable true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 8 = ["ביצה", "בלועה", "ומשקין", "בלועין", "לאפוקי", "פירות", "דמגלו", "וקיימו"]) ∧
    (comparable false true false = false ∧ comparable false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggFruitAndLiquid
