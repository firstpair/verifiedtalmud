import VerifiedTalmud.Catalog
/-! 11a:10. Abaye introduces two distinct offerings of the day, the bull and goat. Counting a designated substitute once for its own kind, the full replacement count requires both positions. The fate of recovered animals is left open. -/
namespace Talmud.AbayeAndTheLostAtonementPair
open Catalog

def words : List String := ["איתיביה", "אביי", "פר", "ושעיר", "של", "יום", "הכפורים", "שאבדו", "והפריש", "אחרים", "תחתיהם"]

abbrev missing131 (bull goat : Bool) := (if bull then 1 else 0) + (if goat then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["איתיביה", "אביי"] ∧
     (words.drop 2).take 5 = ["פר", "ושעיר", "של", "יום", "הכפורים"]) ∧
    ((words.drop 2).take 2 = ["פר","ושעיר"] ∧ missing131 true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["שאבדו", "והפריש", "אחרים", "תחתיהם"]) ∧
    (missing131 b g = 2 ↔ b = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

end Talmud.AbayeAndTheLostAtonementPair
