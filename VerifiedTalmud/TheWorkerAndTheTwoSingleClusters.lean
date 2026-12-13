import VerifiedTalmud.Catalog
/-! 92a:5–7. Allow a positive harvest no larger than the agreement. Having a single cluster in hand differs from contracting for one exactly when work still remains after the first. Assume one cluster has been gathered. A second opportunity within the contract exists exactly when the contract is for more than one. -/
namespace Talmud.TheWorkerAndTheTwoSingleClusters
open Catalog

def paragraph5 : List String := ["איבעית", "אימא", "איכא", "בינייהו", "דרב", "אסי", "דאמר", "רב", "אסי", "אפילו", "לא", "שכרו", "אלא", "לבצור", "אשכול", "אחד", "אוכלו", "ואמר", "רב", "אסי", "אפילו", "לא", "בצר", "אלא", "אשכול", "אחד", "אוכלו"]
def paragraph6 : List String := ["וצריכא", "דאי", "אשמעינן", "הך", "קמייתא", "משום", "דלא", "איכא", "למיתב", "לכליו", "של", "בעל", "הבית", "אבל", "היכא", "דאיכא", "למיתב", "לכליו", "של", "בעל", "הבית", "אימא", "ליתב", "ברישא", "והדר", "ליכול"]
def paragraph7 : List String := ["ואי", "אשמעינן", "בהא", "דאפשר", "לקיומי", "לבסוף", "אבל", "היכא", "דלא", "אפשר", "לקיומי", "לבסוף", "אימא", "לא", "צריכא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def casesOfOne (contract gathered : Nat) := (contract = 1, gathered = 1)

theorem textualCase (c g : Nat) :
    ((words.drop 9).take 7 = ["אפילו", "לא", "שכרו", "אלא", "לבצור", "אשכול", "אחד"] ∧
     (words.drop 20).take 6 = ["אפילו", "לא", "בצר", "אלא", "אשכול", "אחד"]) ∧
    (0 < g → g ≤ c → (((casesOfOne c g).1 ↔ ¬ (casesOfOne c g).2) ↔ (g = 1 ∧ 1 < c))) := by
  refine ⟨by decide, ?_⟩
  simp only [casesOfOne]
  omega

theorem consequence (c : Nat) :
    ((words.drop 49).take 4 = ["ליתב", "ברישא", "והדר", "ליכול"] ∧
     (words.drop 56).take 3 = ["דאפשר", "לקיומי", "לבסוף"] ∧
     (words.drop 61).take 4 = ["דלא", "אפשר", "לקיומי", "לבסוף"]) ∧
    ((∃ k : Nat, 1 < k ∧ k ≤ c) ↔ 1 < c) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨k,h,hk⟩; omega
  · intro h; exact ⟨c,h,Nat.le_refl _⟩

end Talmud.TheWorkerAndTheTwoSingleClusters
