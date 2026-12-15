import VerifiedTalmud.Catalog
/-! 69a:10–11. The reply treats the person awaiting purification as presently unfit and the obligation as not yet incumbent. Fix an otherwise qualifying preparatory act. Model the two stated personal qualifications. -/
namespace Talmud.FitnessBeforePreparatoryOverride
open Catalog

def paragraph10 : List String := ["והזאה", "מאי", "טעמא", "לא", "דחיא", "שבת", "מכדי", "טלטולי", "בעלמא", "הוא", "תדחי", "שבת", "משום", "פסח", "אמר", "רבה", "גזירה", "שמא", "יטלנה", "ויעבירנה", "ארבע", "אמות", "ברשות", "הרבים"]
def paragraph11 : List String := ["ולר'", "אליעזר", "ניעברי'", "דהא", "א\"ר", "אליעזר", "מכשירי", "מצוה", "דוחין", "את", "השבת", "אמרי", "הני", "מילי", "היכא", "דגברא", "גופיה", "חזי", "ורמי", "חיובא", "עליה", "אבל", "הכא", "דגברא", "גופיה", "לא", "חזי", "לא", "רמי", "חיובא", "עליה"]

def words : List String := paragraph10 ++ paragraph11
abbrev overrideApplies (fit incumbent : Bool) := fit && incumbent

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 1 = ["רבה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 2 = ["ולר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 10 = ["אמר", "רבה", "גזירה", "שמא", "יטלנה", "ויעבירנה", "ארבע", "אמות", "ברשות", "הרבים"] ∧
     (words.drop 24).take 3 = ["ולר'", "אליעזר", "ניעברי'"] ∧
     (words.drop 45).take 10 = ["אבל", "הכא", "דגברא", "גופיה", "לא", "חזי", "לא", "רמי", "חיובא", "עליה"]) ∧
    (overrideApplies false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 5 = ["מכשירי", "מצוה", "דוחין", "את", "השבת"] ∧
     (words.drop 38).take 7 = ["היכא", "דגברא", "גופיה", "חזי", "ורמי", "חיובא", "עליה"]) ∧
    (overrideApplies f i = true ↔ f = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases i <;> decide

end Talmud.FitnessBeforePreparatoryOverride
