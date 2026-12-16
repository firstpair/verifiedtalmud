import VerifiedTalmud.Catalog
/-! 11b:12. The question proposes the Sages of the incense ruling. Read with the answer on 12a, an exception where grazing is impossible and a general stipulation both explain incense. The two hypotheses differ only for an item that can be left to graze. The proposal is therefore recorded as a question. -/
namespace Talmud.TheIncenseCandidateInShevuot
open Catalog

def words : List String := ["ורבנן", "דפליגי", "עליה", "דרבי", "שמעון", "מאן", "נינהו", "אי", "נימא", "רבנן", "דקטורת"]

abbrev stip124 (general canGraze : Bool) := general || !canGraze

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["ורבנן", "דפליגי", "עליה", "דרבי", "שמעון", "מאן", "נינהו"] ∧
     (words.drop 7).take 4 = ["אי", "נימא", "רבנן", "דקטורת"]) ∧
    (stip124 g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 4 = ["אי", "נימא", "רבנן", "דקטורת"]) ∧
    (stip124 true c ≠ stip124 false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheIncenseCandidateInShevuot
