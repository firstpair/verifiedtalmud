import VerifiedTalmud.Catalog
/-! 26a:14. Rav Naḥman’s case continues on 26b. Count the loser among the travelers and leave the unseen finder outside the group. With three travelers the loser faces two possible denials. Under the stated assumptions the initial ruling treats that uncertainty as grounds for despair. -/
namespace Talmud.TheSelaAndTheNumberOfCompanions
open Catalog

def words : List String := ["ואזדא", "רב", "נחמן", "לטעמיה", "דאמר", "רב", "נחמן", "ראה", "סלע"]

abbrev singleClaim131 (groupSize : Nat) := groupSize - 1 = 1

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["דאמר", "רב", "נחמן", "ראה", "סלע"]) ∧
    (singleClaim131 n ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold singleClaim131
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 2 = ["ראה", "סלע"]) ∧
    (3 ≤ n → 1 < n - 1 ∧ ¬ singleClaim131 n) := by
  refine ⟨by decide, ?_⟩
  unfold singleClaim131
  omega

end Talmud.TheSelaAndTheNumberOfCompanions
