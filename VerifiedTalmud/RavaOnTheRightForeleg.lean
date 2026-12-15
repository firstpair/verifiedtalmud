import VerifiedTalmud.Catalog
/-! 134b:15–16. The flags mark that the part is the foreleg and that it is the right one. The baraita reads “the foreleg” as the right foreleg. Same flags. As Rava said of the thigh, the definite article marks the distinguished (right) one; so any foreleg given must be the right one. -/
namespace Talmud.RavaOnTheRightForeleg
open Catalog

def paragraph15 : List String := ["גמ׳", "ת\"ר", "(דברים", "יח,", "ג)", "הזרוע", "זה", "זרוע", "ימין", "אתה", "אומר", "זה", "זרוע", "ימין", "או", "אינו", "אלא", "זרוע", "שמאל", "ת\"ל", "הזרוע"]
def paragraph16 : List String := ["מאי", "תלמודא", "כדאמר", "רבא", "הירך", "המיומנת", "שבירך", "הכא", "נמי", "הזרוע", "המיומן", "שבזרוע"]

def words : List String := paragraph15 ++ paragraph16
abbrev givenToPriest (foreleg right : Bool) : Bool := foreleg && right

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["הזרוע", "זה", "זרוע", "ימין"]) ∧
    (givenToPriest true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 5 = ["הכא", "נמי", "הזרוע", "המיומן", "שבזרוע"]) ∧
    (givenToPriest f r = true → r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.RavaOnTheRightForeleg
