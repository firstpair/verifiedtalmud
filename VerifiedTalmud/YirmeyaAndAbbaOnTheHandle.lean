import VerifiedTalmud.Catalog
/-! 65a:5. The entire four-word condition occurs twice, with the attribution to Yohanan between the occurrences. The second occurrence is immediately followed by the ruling. The first answer follows the question and the words introducing the response. It exactly equals the last word of the independent report. -/
namespace Talmud.YirmeyaAndAbbaOnTheHandle
open Catalog

def words : List String := ["בעא", "מיניה", "רבי", "ירמיה", "מרבי", "אבא", "עשתה", "לה", "בית", "יד", "מהו", "א\"ל", "מותר", "איתמר", "[נמי]", "אמר", "רב", "נחמן", "בר", "אושעיא", "א\"ר", "יוחנן", "עשתה", "לה", "בית", "יד", "מותר"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 6).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 1 = ["ירמיה"]) else
  if p = «rabbi-abba» then decide ((words.drop 4).take 2 = ["מרבי", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["בעא", "מיניה", "רבי", "ירמיה", "מרבי", "אבא"] ∧
     (words.drop 6).take 5 = ["עשתה", "לה", "בית", "יד", "מהו"] ∧
     (words.drop 21).take 6 = ["יוחנן", "עשתה", "לה", "בית", "יד", "מותר"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 4 < 21 ∧ hits.getLast? = some (21 + 1) ∧ hits.getLast?.getD 0 + 5 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 2 = ["א\"ל", "מותר"] ∧
     (words.drop 22).take 5 = ["עשתה", "לה", "בית", "יד", "מותר"]) ∧
    (words[11 + 1]? = words.getLast? ∧ words.getLast? ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YirmeyaAndAbbaOnTheHandle
