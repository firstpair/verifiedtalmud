import VerifiedTalmud.Catalog
/-! 10a:12. The same three-word attribution occurs twice. Only two words separate its first end from the second beginning. The five-word question begins immediately after the second attribution. A single citation marker then introduces the five-word verse. -/
namespace Talmud.GiddelAndRavOnTheOathReading
open Catalog

def words : List String := ["אי", "מדחנניה", "בן", "אחי", "רבי", "יהושע", "דלמא", "כרב", "גידל", "אמר", "רב", "דאמר", "רב", "גידל", "אמר", "רב", "מנין", "שנשבעין", "לקיים", "את", "המצוה", "שנאמר", "נשבעתי", "ואקיימה", "לשמור", "משפטי", "צדקך"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 12).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 14).take 3 = ["אמר", "רב", "מנין"]) else
  if p = «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» then decide ((words.drop 1).take 5 = ["מדחנניה", "בן", "אחי", "רבי", "יהושע"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 6 = ["אי", "מדחנניה", "בן", "אחי", "רבי", "יהושע"] ∧
     (words.drop 6).take 5 = ["דלמא", "כרב", "גידל", "אמר", "רב"] ∧
     (words.drop 11).take 5 = ["דאמר", "רב", "גידל", "אמר", "רב"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 5 = hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 5 = ["מנין", "שנשבעין", "לקיים", "את", "המצוה"] ∧
     (words.drop 22).take 5 = ["נשבעתי", "ואקיימה", "לשמור", "משפטי", "צדקך"]) ∧
    (hits.getLast?.getD 0 + 3 = 16 ∧ 16 + 6 = 22 ∧ 22 + 5 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiddelAndRavOnTheOathReading
