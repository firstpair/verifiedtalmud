import VerifiedTalmud.Catalog
/-! 73b:8–9. The flags mark that the witnesses were found to be conspirers and that their testimony concerned the slave’s eye. Then they pay the value of the eye to the slave. The flags mark that the slave goes free for the eye and that the eye was lost. Then the value of his eye is already his, so the plain case would make no sense; Rava explains it otherwise. -/
namespace Talmud.ConspiringWitnessesAndTheSlavesEye
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דתניא", "מעידני", "באיש", "פלוני", "שסימא", "את", "עין", "עבדו", "והפיל", "את", "שינו", "שהרי", "הרב", "אומר", "כן", "ונמצאו", "זוממין", "משלמין", "דמי", "עין", "לעבד"]
def paragraph9 : List String := ["היכי", "דמי", "אילימא", "כדקתני", "דליכא", "כת", "אחרינא", "משלמין", "דמי", "עין", "לעבד", "בתר", "דמפקי", "ליה", "לחירות", "דמי", "עינו", "קבעי", "שלומי"]

def words : List String := paragraph8 ++ paragraph9
abbrev payEyeToSlave (conspirers eyeClaim : Bool) : Bool := conspirers && eyeClaim
abbrev eyeValueToFreedSlave (freed eyeLost : Bool) : Bool := freed && eyeLost

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מנא"]) else
  false

theorem textualCase (c e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 4 = ["משלמין", "דמי", "עין", "לעבד"]) ∧
    (payEyeToSlave c e = true ↔ c = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

theorem consequence (f l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 8 = ["בתר", "דמפקי", "ליה", "לחירות", "דמי", "עינו", "קבעי", "שלומי"]) ∧
    (eyeValueToFreedSlave f l = true ↔ f = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.ConspiringWitnessesAndTheSlavesEye
