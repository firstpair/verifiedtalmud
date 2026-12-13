import VerifiedTalmud.Catalog
/-! 40a:8. The full expression occurs three times, reporting a past kindness, the dying request and its fulfillment. Only the last occurrence follows the direction to compel the heirs. All three precede the stated rationale. -/
namespace Talmud.ThreeOccurrencesOfSatisfaction
open Catalog

def words : List String := ["כי", "אתא", "רב", "שמואל", "בר", "יהודה", "אמר", "רבי", "יוחנן", "מי", "שאמר", "בשעת", "מיתתו", "פלונית", "שפחתי", "קורת", "רוח", "עשתה", "לי", "יעשה", "לה", "קורת", "רוח", "כופין", "את", "היורשין", "ועושין", "לה", "קורת", "רוח", "מ\"ט", "מצוה", "לקיים", "דברי", "המת"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 15).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 2).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 15).take 4 = ["קורת", "רוח", "עשתה", "לי"] ∧
     (words.drop 19).take 4 = ["יעשה", "לה", "קורת", "רוח"] ∧
     (words.drop 26).take 4 = ["ועושין", "לה", "קורת", "רוח"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 23).take 3 = ["כופין", "את", "היורשין"] ∧
     (words.drop 31).take 4 = ["מצוה", "לקיים", "דברי", "המת"]) ∧
    ((hits.filter (· > 23)).length = 1 ∧ hits.all (· < 31) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOccurrencesOfSatisfaction
