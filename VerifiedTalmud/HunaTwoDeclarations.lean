import VerifiedTalmud.Catalog
/-! 30b:20. Only Rav Huna’s example has an explicit object in this paragraph. The second speaker is not assigned a generation. The second speaker’s four-word name is followed by the verb alone on this side. -/
namespace Talmud.HunaTwoDeclarations
open Catalog

def words : List String := ["איני", "והא", "רב", "הונא", "אפקר", "חושלי", "רב", "אדא", "בר", "אהבה", "אפקר"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 1 = ["הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 4 = ["רב", "הונא", "אפקר", "חושלי"] ∧
     (words.drop 6).take 5 = ["רב", "אדא", "בר", "אהבה", "אפקר"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 1 = 5 ∧ hits.headD 0 + 2 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 1 = ["חושלי"] ∧
     (words.drop 6).take 5 = ["רב", "אדא", "בר", "אהבה", "אפקר"]) ∧
    (6 + 4 = hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 + 1 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaTwoDeclarations
