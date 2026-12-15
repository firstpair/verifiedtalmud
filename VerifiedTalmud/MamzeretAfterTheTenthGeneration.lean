import VerifiedTalmud.Catalog
/-! 78b:7–8. The analogy works only from the tenth generation on; nine generations precede it. The flags mark that the person is male and that the person is female. The mishna forbids both alike, which the Gemara reconciles with the analogy by “infer from it and leave it in its place”. Reish Lakish appears only in the English. -/
namespace Talmud.MamzeretAfterTheTenthGeneration
open Catalog

def paragraph7 : List String := ["אי", "מה", "להלן", "מיד", "אף", "כאן", "מיד", "כי", "אהני", "גזירה", "שוה", "מעשירי", "ואילך"]
def paragraph8 : List String := ["והאנן", "תנן", "ממזרים", "ונתינין", "אסורין", "ואיסורן", "איסור", "עולם", "אחד", "זכרים", "ואחד", "נקבות", "לא", "קשיא", "הא", "כמאן", "דאמר", "דון", "מינה", "ומינה"]

def words : List String := paragraph7 ++ paragraph8
abbrev generationsBefore (start : Nat) : Nat := start - 1
abbrev forbiddenForever (male female : Bool) : Bool := male || female

theorem textualCase (g : Nat) :
    ((words.drop 7).take 6 = ["כי", "אהני", "גזירה", "שוה", "מעשירי", "ואילך"]) ∧
    (g = 10 → generationsBefore g = 9) := by
  refine ⟨by decide, ?_⟩
  unfold generationsBefore
  omega

theorem consequence (m f : Bool) :
    ((words.drop 21).take 4 = ["אחד", "זכרים", "ואחד", "נקבות"]) ∧
    (forbiddenForever m f = true ↔ m = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.MamzeretAfterTheTenthGeneration
