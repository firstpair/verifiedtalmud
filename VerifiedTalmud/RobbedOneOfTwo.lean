import VerifiedTalmud.Catalog
/-! 37a:4. He robbed one of two of a maneh and does not know which, so he gives each a maneh, a hundred dinars to each claimant. The flags mark his own admission and his uncertainty. Having admitted of his own accord, he pays both. -/
namespace Talmud.RobbedOneOfTwo
open Catalog

def words : List String := ["מתני׳", "אמר", "לשנים", "גזלתי", "לאחד", "מכם", "מנה", "ואיני", "יודע", "איזה", "מכם", "או", "אביו", "של", "אחד", "מכם", "הפקיד", "לי", "מנה", "ואיני", "יודע", "איזה", "הוא", "נותן", "לזה", "מנה", "ולזה", "מנה", "שהודה", "מפי", "עצמו"]

abbrev pays (claimants : Nat) : Nat := 100 * claimants
abbrev paysEach (admitted unsure : Bool) := admitted && unsure

theorem textualCase (n : Nat) :
    ((words.drop 23).take 5 = ["נותן", "לזה", "מנה", "ולזה", "מנה"]) ∧
    (pays 2 = 200 ∧ pays (n + 1) = pays n + 100) := by
  refine ⟨by decide, ?_⟩
  unfold pays
  omega

theorem consequence (u : Bool) :
    ((words.drop 28).take 3 = ["שהודה", "מפי", "עצמו"]) ∧
    (paysEach true true = true ∧ paysEach false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RobbedOneOfTwo
