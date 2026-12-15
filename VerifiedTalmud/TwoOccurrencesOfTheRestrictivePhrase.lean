import VerifiedTalmud.Catalog
/-! 108b:1–3. Treat the three involuntary cases as one group under the first restrictive phrase. Compare a single occurrence with the doubled text. Model only the intent and subject exclusions in the passage. Passing them is not a sufficient test of liability. -/
namespace Talmud.TwoOccurrencesOfTheRestrictivePhrase
open Catalog

def paragraph1 : List String := ["למעוטי", "שוגג", "אנוס", "ומוטעה", "אי", "הכי", "הכא", "נמי", "מיבעי", "למעוטי", "אנוס", "שוגג", "ומוטעה"]
def paragraph2 : List String := ["תרי", "ההוא", "כתיבי"]
def paragraph3 : List String := ["ואלא", "לה'", "למה", "לי", "להוציא", "שעיר", "המשתלח:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev spare (occurrences : Nat) := occurrences - 1
abbrev candidate (intentional sentAway : Bool) := intentional && !sentAway

theorem textualCase (n : Nat) :
    ((words.drop 0).take 4 = ["למעוטי", "שוגג", "אנוס", "ומוטעה"] ∧
     (words.drop 13).take 3 = ["תרי", "ההוא", "כתיבי"]) ∧
    (spare 1 = 0 ∧ spare 2 = 1 ∧ spare (n+1) = n) := by
  refine ⟨by decide, ?_⟩
  unfold spare
  omega

theorem consequence (i : Bool) :
    ((words.drop 16).take 7 = ["ואלא", "לה'", "למה", "לי", "להוציא", "שעיר", "המשתלח:"]) ∧
    (candidate i true ≠ candidate i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoOccurrencesOfTheRestrictivePhrase
