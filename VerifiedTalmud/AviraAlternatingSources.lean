import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4b:4. The unprefixed names differ by one letter. Each appears immediately after the four-word formula. Each introduction follows a time adverb. The statement begins after the second authority. -/
namespace Talmud.AviraAlternatingSources
open Catalog

def words : List String := ["דרש", "רב", "עוירא", "זמנין", "אמר", "לה", "משמיה", "דרבי", "אמי", "וזמנין", "אמר", "לה", "משמיה", "דרבי", "אסי", "כל", "האוכל", "לחם", "בלא", "נטילת", "ידים", "כאילו", "בא", "על", "אשה", "זונה", "שנאמר", "(משלי", "ו,", "כו)", "כי", "בעד", "אשה", "זונה", "עד", "ככר", "לחם"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 2).take 1 = ["עוירא"]) else
  if p = «rabbi-assi» then decide ((words.drop 14).take 1 = ["אסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase  :
    (participant «rabbi-ammi» = true) ∧
    ((inPassage «rav-avira» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 0).take 3 = ["דרש", "רב", "עוירא"] ∧
     (words.drop 7).take 2 = ["דרבי", "אמי"] ∧
     (words.drop 13).take 2 = ["דרבי", "אסי"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 4 = 8 ∧ hits.getLast?.getD 0 + 4 = 14)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-ammi» = true) ∧
    ((inPassage «rav-avira» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 3).take 2 = ["זמנין", "אמר"] ∧
     (words.drop 9).take 2 = ["וזמנין", "אמר"] ∧
     (words.drop 15).take 3 = ["כל", "האוכל", "לחם"]) ∧
    (hits.headD 0 = 3 + 1 ∧ hits.getLast?.getD 0 = 9 + 1 ∧ hits.getLast?.getD 0 + 5 = 15)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AviraAlternatingSources
