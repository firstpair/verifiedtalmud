import VerifiedTalmud.Catalog
/-! 70b:5. Three uses of the same introductory term point to different first words, respectively new grain, leaven and tithe. The last two are assigned to Yosef and Pappa. The explanatory clause follows the last introductory word and its two-word object without intervening text. Yosef’s attribution precedes Pappa’s. -/
namespace Talmud.YosefAndPappaOnThreeApplications
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "לענין", "חדש", "רב", "יוסף", "אמר", "לענין", "חמץ", "בפסח", "רב", "פפא", "אמר", "לענין", "מעשר", "שני", "דאי", "אכיל", "ליה", "חוץ", "לחומה", "לקי"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 3).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 2 = ["רב", "יוסף"]) else
  if p = «rav-pappa» then decide ((words.drop 11).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 3).take 2 = ["לענין", "חדש"] ∧
     (words.drop 8).take 3 = ["לענין", "חמץ", "בפסח"] ∧
     (words.drop 14).take 3 = ["לענין", "מעשר", "שני"]) ∧
    (hits.length = 3 ∧ (hits.map fun i => words[i+1]?).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 3 = ["רב", "יוסף", "אמר"] ∧
     (words.drop 11).take 3 = ["רב", "פפא", "אמר"] ∧
     (words.drop 17).take 6 = ["דאי", "אכיל", "ליה", "חוץ", "לחומה", "לקי"]) ∧
    (hits.getLast?.getD 0 + 3 = 17 ∧ 5 < 11) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefAndPappaOnThreeApplications
