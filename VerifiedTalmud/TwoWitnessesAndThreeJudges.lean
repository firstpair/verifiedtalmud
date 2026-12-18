import VerifiedTalmud.Catalog
/-! 25b:12. Compare the two signatories in the analogy with the three judges required here. Treat both counts as minima for this comparison. Compare only the two proposed quorum sizes, assuming qualified judges. -/
namespace Talmud.TwoWitnessesAndThreeJudges
open Catalog

def words : List String := ["מ\"ש", "מהא", "דתנן", "עדים", "החתומים", "על", "שדה", "מקח", "ועל", "גט", "אשה", "לא", "חשו", "חכמים", "לדבר", "זה", "היא", "גופה", "קמשמע", "לן", "לאפוקי", "ממ\"ד", "מיאון", "בפני", "שנים", "קמשמע", "לן", "מיאון", "בג'"]

abbrev panel2095 (n : Nat) := 2 ≤ n ∧ ¬ 3 ≤ n

theorem textualCase (n : Nat) :
    ((words.drop 3).take 13 = ["עדים", "החתומים", "על", "שדה", "מקח", "ועל", "גט", "אשה", "לא", "חשו", "חכמים", "לדבר", "זה"] ∧
     (words.drop 25).take 4 = ["קמשמע", "לן", "מיאון", "בג'"]) ∧
    (panel2095 n ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold panel2095
  omega

theorem consequence (n : Nat) :
    ((words.drop 20).take 9 = ["לאפוקי", "ממ\"ד", "מיאון", "בפני", "שנים", "קמשמע", "לן", "מיאון", "בג'"]) ∧
    ((2 ≤ n ∧ ¬ 3 ≤ n ∧ 3 ≤ n+1) ↔ n+1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoWitnessesAndThreeJudges
