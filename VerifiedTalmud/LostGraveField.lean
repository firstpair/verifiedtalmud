import VerifiedTalmud.Catalog
/-! 10a:10–11. The flag records that a grave was found in a field where one had been lost. The names of the disputants are abbreviated in this text and are not modeled. Identify the grave found with the grave lost, as the first view does. -/
namespace Talmud.LostGraveField
open Catalog

def paragraph10 : List String := ["על", "ובדק", "ואשכח", "פלוגתא", "דר'", "ורשב\"ג"]
def paragraph11 : List String := ["דתניא", "שדה", "שנאבד", "בה", "קבר", "הנכנס", "לתוכה", "טמא", "נמצא", "בה", "קבר", "הנכנס", "לתוכה", "טהור", "שאני", "אומר", "קבר", "שאבד", "הוא", "קבר", "שנמצא", "דברי", "ר'", "רשב\"ג", "אומר", "תיבדק", "כל", "השדה", "כולה"]

def words : List String := paragraph10 ++ paragraph11
abbrev pure (graveFound : Bool) := graveFound

theorem textualCase (f : Bool) :
    ((words.drop 7).take 13 = ["שדה", "שנאבד", "בה", "קבר", "הנכנס", "לתוכה", "טמא", "נמצא", "בה", "קבר", "הנכנס", "לתוכה", "טהור"]) ∧
    (pure f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (lost found : Nat) :
    ((words.drop 0).take 3 = ["על", "ובדק", "ואשכח"] ∧
     (words.drop 20).take 7 = ["שאני", "אומר", "קבר", "שאבד", "הוא", "קבר", "שנמצא"]) ∧
    (lost = 1 → found = 1 → lost - found = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LostGraveField
