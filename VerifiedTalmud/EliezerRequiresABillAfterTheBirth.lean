import VerifiedTalmud.Catalog
/-! 36b:6. In the case of a nonviable child the baraita requires a bill of divorce. The edition contrasts the mishna’s permission to remain together. The aligned explanation assumes a valid bond on both views. It distinguishes the later requirement to separate from the existence of that bond. -/
namespace Talmud.EliezerRequiresABillAfterTheBirth
open Catalog

def words : List String := ["אין", "הולד", "של", "קיימא", "כו':", "תנא", "משום", "רבי", "אליעזר", "אמרו", "יוציא", "בגט"]

abbrev separation (eliezer : Bool) := eliezer
abbrev validBond (_eliezer : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["אין", "הולד", "של", "קיימא"] ∧
     (words.drop 5).take 7 = ["תנא", "משום", "רבי", "אליעזר", "אמרו", "יוציא", "בגט"]) ∧
    (separation true = true ∧ separation false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 2 = ["יוציא", "בגט"]) ∧
    (validBond e = true ∧ separation e ≠ separation (!e)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EliezerRequiresABillAfterTheBirth
