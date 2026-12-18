import VerifiedTalmud.Catalog
/-! 3b:1–3. Treat division into separate spaces and an independent inference as alternative grounds for protection. The ordinary distinction affects the result only in the absence of the second ground. For an earthenware vessel ordinary division is unavailable. The separate a fortiori inference accounts for the difference from the Rabbis. -/
namespace Talmud.ThePartitionAndTheIndependentInference
open Catalog

def paragraph1 : List String := ["אם", "הציל", "במת", "חמור", "שכן", "חלוקה", "באוהלין", "תציל", "בכלי", "חרש", "הקל", "שאין", "חלוקין", "באוהלין"]
def paragraph2 : List String := ["התינח", "לרבנן", "לרבי", "אליעזר", "מאי", "איכא", "למימר"]
def paragraph3 : List String := ["ר'", "אליעזר", "קל", "וחומר", "קאמר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev protect1405 (divisible inference : Bool) := divisible || inference

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 3 = ["שכן", "חלוקה", "באוהלין"] ∧
     (words.drop 11).take 3 = ["שאין", "חלוקין", "באוהלין"]) ∧
    (protect1405 true q ≠ protect1405 false q ↔ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (q : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 5 = ["לרבי", "אליעזר", "מאי", "איכא", "למימר"] ∧
     (words.drop 21).take 5 = ["ר'", "אליעזר", "קל", "וחומר", "קאמר"]) ∧
    (protect1405 false q = true ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.ThePartitionAndTheIndependentInference
