import VerifiedTalmud.Catalog
/-! 43b:1–2. Compare denial of the decree with acceptance restricted to a prior marriage. Fix divorce and consider only this waiting period. Take true for a completed marriage and false for betrothal alone, as in the proposed emendation. -/
namespace Talmud.TwoRepliesAboutYoseisWaitingPeriod
open Catalog

def paragraph1 : List String := ["ולית", "ליה", "לרבי", "יוסי", "להבחין"]
def paragraph2 : List String := ["לית", "ליה", "ואיבעית", "אימא", "לעולם", "אית", "ליה", "ואימא", "רבי", "יוסי", "אומר", "כל", "ארוסות", "גרושות", "ינשאו"]

def words : List String := paragraph1 ++ paragraph2
abbrev waitRequired (acceptsDecree married : Bool) := acceptsDecree && married

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["לרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["ולית", "ליה", "לרבי", "יוסי", "להבחין"] ∧
     (words.drop 5).take 7 = ["לית", "ליה", "ואיבעית", "אימא", "לעולם", "אית", "ליה"]) ∧
    (waitRequired false false = false ∧ waitRequired true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 7 = ["רבי", "יוסי", "אומר", "כל", "ארוסות", "גרושות", "ינשאו"]) ∧
    (waitRequired true m ≠ waitRequired false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoRepliesAboutYoseisWaitingPeriod
