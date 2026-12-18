import VerifiedTalmud.Catalog
/-! Complete the proposed plea on 40a with the innocuous ox case on 40b. Hold the evidence and other defenses fixed. Treat an effective admission before testimony as exempting a fine. The plea assumes half damages are a fine. The competing monetary classification in the following paragraph leaves the payment due on admission. -/
namespace Talmud.TheBorrowersAdmission
open Catalog

def earlier : List String := ["ונימא", "ליה"]
def later : List String := ["אם", "תם", "הוה", "מודינא", "ומפטרינא"]

abbrev due1878 (fine admitted : Bool) := !(fine && admitted)

theorem textualCase (f : Bool) :
    (earlier ++ later.take 3 = ["ונימא","ליה","אם","תם","הוה"]) ∧
    (due1878 f false ≠ due1878 f true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f a : Bool) :
    (earlier = ["ונימא","ליה"] ∧ later.drop 3 = ["מודינא","ומפטרינא"]) ∧
    (due1878 f a = false ↔ f = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

end Talmud.TheBorrowersAdmission
