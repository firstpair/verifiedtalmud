import VerifiedTalmud.Catalog
/-! 65a:7. Rav Huna conceded that the halakha follows Rav Naḥman; the function returns the Sage whose view prevails in this exchange. Rav Huna explains that Rav Naḥman is near the Exilarch’s gate, where judges are frequent, so he is more versed in monetary law; the flags mark nearness to the gate and the presence of judges. -/
namespace Talmud.HalakhaNearTheExilarchsGate
open Catalog

def words : List String := ["אמר", "ליה", "רב", "נחמן", "לרב", "הונא", "הלכתא", "כוותין", "או", "הלכתא", "כוותייכו", "אמר", "ליה", "הלכתא", "כוותייכו", "דמקרביתו", "לבבא", "דריש", "גלותא", "דשכיחי", "דייני:"]

abbrev halakhaFollows (asker answerer : Person) : Person := if asker = «rav-nachman-b-yaakov» ∧ answerer = «rav-huna» then «rav-nachman-b-yaakov» else answerer
abbrev reason (nearGate judgesFound : Bool) : Bool := nearGate && judgesFound

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 9).take 2 = ["הלכתא", "כוותייכו"]) ∧
    (halakhaFollows «rav-nachman-b-yaakov» «rav-huna» = «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n j : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 15).take 4 = ["דמקרביתו", "לבבא", "דריש", "גלותא"]) ∧
    (reason n j = true ↔ n = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases j <;> decide

end Talmud.HalakhaNearTheExilarchsGate
