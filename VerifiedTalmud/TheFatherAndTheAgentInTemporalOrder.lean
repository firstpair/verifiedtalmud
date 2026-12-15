import VerifiedTalmud.Catalog
/-! 78b:14. Use recorded times and compare the father’s act with his authorized agent’s act. Exhibit opposite priority assignments compatible with the same unordered pair of distinct times. Leave the unfinished uncertainty clause open. -/
namespace Talmud.TheFatherAndTheAgentInTemporalOrder
open Catalog

def words : List String := ["מתני׳", "מי", "שנתן", "רשות", "לשלוחו", "לקדש", "את", "בתו", "והלך", "הוא", "וקדשה", "אם", "שלו", "קדמו", "קידושיו", "קידושין", "ואם", "של", "שלוחו", "קדמו", "קידושיו", "קידושין", "ואם", "אינו", "ידוע"]

abbrev earlier60 (father agent : Nat) := (decide (father < agent),decide (agent < father))

theorem textualCase (f a : Nat) :
    ((words.drop 11).take 11 = ["אם", "שלו", "קדמו", "קידושיו", "קידושין", "ואם", "של", "שלוחו", "קדמו", "קידושיו", "קידושין"]) ∧
    (earlier60 f a ≠ (true,true)) := by
  refine ⟨by decide, ?_⟩
  simp [earlier60] <;> omega

theorem consequence (f a : Nat) :
    ((words.drop 16).take 9 = ["ואם", "של", "שלוחו", "קדמו", "קידושיו", "קידושין", "ואם", "אינו", "ידוע"]) ∧
    (f < a → earlier60 f a = (true,false) ∧ earlier60 a f = (false,true)) := by
  refine ⟨by decide, ?_⟩
  simp [earlier60] <;> omega

end Talmud.TheFatherAndTheAgentInTemporalOrder
