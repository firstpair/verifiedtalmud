import VerifiedTalmud.Catalog
/-! 31a:13. Restrict to the transaction in the discussion. The two inputs record an interest outcome in each of two possible branches. Compare barring either branch with barring only certain interest. Use nonnegative branch amounts. Compare the larger possible exposure with the amount common to both outcomes. This measures exposure, not a legal award. -/
namespace Talmud.ConditionalInterestExposure
open Catalog

def words : List String := ["מאי", "בינייהו", "צד", "אחד", "ברבית", "איכא", "בינייהו", "תנא", "קמא", "סבר", "צד", "אחד", "ברבית", "אסור", "ור'", "יהודה", "סבר", "צד", "אחד", "ברבית", "מותר"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 5 = ["צד", "אחד", "ברבית", "איכא", "בינייהו"] ∧
     (words.drop 14).take 7 = ["ור'", "יהודה", "סבר", "צד", "אחד", "ברבית", "מותר"]) ∧
    ((a || b) ≠ (a && b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["תנא", "קמא", "סבר", "צד", "אחד", "ברבית", "אסור"]) ∧
    (min a b < max a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ConditionalInterestExposure
