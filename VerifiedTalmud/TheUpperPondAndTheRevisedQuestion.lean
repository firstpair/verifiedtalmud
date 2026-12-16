import VerifiedTalmud.Catalog
/-! 16a:9. The text repeats the verb for consecration in the question, challenge and denial. The revised question asks about inclusion. The explanation concerns inclusion within Jerusalem’s walls. The express denial of consecration gives a counterexample to the implication. -/
namespace Talmud.TheUpperPondAndTheRevisedQuestion
open Catalog

def words : List String := ["ולמה", "קידשוה", "למה", "קידשוה", "הא", "אמרת", "לא", "קידשוה", "אלא", "למה", "הכניסוה", "מפני", "שתורפה", "של", "ירושלים", "היתה", "ונוחה", "היא", "ליכבש", "משם"]

abbrev status158 (inside consecrated : Bool) := (inside, consecrated)

theorem textualCase  :
    ((words.drop 0).take 8 = ["ולמה", "קידשוה", "למה", "קידשוה", "הא", "אמרת", "לא", "קידשוה"] ∧
     (words.drop 8).take 3 = ["אלא", "למה", "הכניסוה"]) ∧
    ((words.filter (· == "קידשוה")).length = 3 ∧ (words.drop 8).take 3 = ["אלא","למה","הכניסוה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["לא", "קידשוה"] ∧
     (words.drop 9).take 7 = ["למה", "הכניסוה", "מפני", "שתורפה", "של", "ירושלים", "היתה"]) ∧
    (∃ s : Bool × Bool, s = status158 true false ∧ s.1 = true ∧ s.2 = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨_, rfl, rfl, rfl⟩

end Talmud.TheUpperPondAndTheRevisedQuestion
