import VerifiedTalmud.Catalog
/-! 58b:14. Both speakers have separate reporting verbs. The doubled bar in the first name is preserved. The second attribution occupies the remaining three words. No content of the report is attributed on this evidence alone. -/
namespace Talmud.HanaTransmissionBoundary
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 0).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"] ∧
     (words.drop 5).take 3 = ["אמר", "רבי", "יוחנן"]) ∧
    (hits = [0,5]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"] ∧
     (words.drop 6).take 2 = ["רבי", "יוחנן"]) ∧
    (hits.getLast?.getD 0 + 3 = words.length ∧ 6 + 2 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HanaTransmissionBoundary
