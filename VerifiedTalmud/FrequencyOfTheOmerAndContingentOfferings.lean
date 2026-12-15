import VerifiedTalmud.Catalog
/-! 60b:15–16. Compare annual counts as one interpretation of frequency. The comparison offerings depend on events that need not occur. Use Yehuda’s zero-occurrence possibility as a counterexample without estimating long-run frequency. -/
namespace Talmud.FrequencyOfTheOmerAndContingentOfferings
open Catalog

def paragraph15 : List String := ["ומאי", "פרכת", "רבי", "שמעון", "פריך", "הכי", "מה", "להצד", "השוה", "שבהן", "שכן", "מצויין"]
def paragraph16 : List String := ["ורבי", "יהודה", "אדרבה", "הא", "מצוייה", "טפי", "הנך", "זימנין", "דלא", "משכחת", "לה", "כלל"]

def words : List String := paragraph15 ++ paragraph16
abbrev moreFrequent (other : Nat) : Prop := 1 < other

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 10 = ["רבי", "שמעון", "פריך", "הכי", "מה", "להצד", "השוה", "שבהן", "שכן", "מצויין"] ∧
     (words.drop 12).take 6 = ["ורבי", "יהודה", "אדרבה", "הא", "מצוייה", "טפי"]) ∧
    (moreFrequent n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold moreFrequent; omega

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 6 = ["הנך", "זימנין", "דלא", "משכחת", "לה", "כלל"]) ∧
    (¬ ∀ n : Nat, moreFrequent n) := by
  refine ⟨by decide, ?_⟩
  intro h; have h0 := h 0; unfold moreFrequent at h0; omega

end Talmud.FrequencyOfTheOmerAndContingentOfferings
