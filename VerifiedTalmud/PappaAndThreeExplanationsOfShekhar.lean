import VerifiedTalmud.Catalog
/-! 49b:5. The introductory term occurs three times and its positions are exactly two words apart. Each occurrence introduces a different following word. Locate the second introduction of Rav Pappa after the last gloss and before both of Rava’s appearances. The same two-word name recurs in the two introductions of Rav Pappa. -/
namespace Talmud.PappaAndThreeExplanationsOfShekhar
open Catalog

def words : List String := ["מאי", "משמע", "אמר", "רב", "פפא", "שכר", "לשון", "שתיה", "לשון", "שביעה", "לשון", "שכרות", "אמר", "רב", "פפא", "שמע", "מינה", "כי", "שבע", "איניש", "חמרא", "מגרוניה", "שבע", "אמר", "רבא", "צורבא", "מרבנן", "דלא", "נפישא", "ליה", "חמרא", "ליגמע", "גמועי", "רבא", "אכסא", "דברכתא", "אגמע", "גמועי"]

def readings := (List.range words.length).filter fun i => words[i]? == words[6]?

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 7 = ["שכר", "לשון", "שתיה", "לשון", "שביעה", "לשון", "שכרות"]) ∧
    (readings = [6, 8, 10] ∧ (readings.map fun i => words[i+1]?).eraseDups.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["אמר", "רב", "פפא", "שמע", "מינה"] ∧
     (words.drop 23).take 4 = ["אמר", "רבא", "צורבא", "מרבנן"] ∧
     (words.drop 33).take 3 = ["רבא", "אכסא", "דברכתא"]) ∧
    (let i := 12; readings.getLast? = some (i-2) ∧ (words.drop 3).take 2 = (words.drop (i+1)).take 2 ∧ i < 23 ∧ 23 < 33) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaAndThreeExplanationsOfShekhar
