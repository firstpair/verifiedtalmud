import VerifiedTalmud.Catalog
/-! 23a:7. The flags mark that the oil is only contiguous with the handful on the altar and that contiguous substances count as ascending. The handful is complete with that oil exactly when contiguity counts. Rava raises the dilemma; Ravina (the catalog’s ravina-(i), Rav Ashi’s colleague) asks Rav Ashi whether it is the dispute of Rabbi Yoḥanan and Reish Lakish. -/
namespace Talmud.OilSqueezedOntoTheWood
open Catalog

def words : List String := ["בעי", "רבא", "קומץ", "שמיצה", "שמנו", "על", "גבי", "עצים", "מהו", "חיבורי", "עולין", "כעולין", "דמו", "או", "לאו", "כעולין", "דמו", "אמר", "ליה", "רבינא", "לרב", "אשי", "לאו", "היינו", "דרבי", "יוחנן", "וריש", "לקיש"]

abbrev countsAsHandful (contiguous connectedCounts : Bool) : Bool := !contiguous || connectedCounts
abbrev raiser : Person := «rava»
abbrev comparer : Person := «ravina-(i)»
abbrev addressee : Person := «rav-ashi»
abbrev disputants : List Person := [«rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «ravina-(i)» then decide ((words.drop 19).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 4 = ["חיבורי", "עולין", "כעולין", "דמו"]) ∧
    (countsAsHandful true c = c ∧ countsAsHandful false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 7 = ["אמר", "ליה", "רבינא", "לרב", "אשי", "לאו", "היינו"]) ∧
    (raiser = «rava» ∧ comparer = «ravina-(i)» ∧ addressee = «rav-ashi» ∧ disputants = [«rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilSqueezedOntoTheWood
