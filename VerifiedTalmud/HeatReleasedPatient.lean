import VerifiedTalmud.Catalog
/-! 71a:19. The first flag marks a male currently fit for circumcision. Rava reads the verse as addressing only such a person. Rava’s case is one whose fever has released him, so that he has become fit. The waiting period discussed next is not modeled. -/
namespace Talmud.HeatReleasedPatient
open Catalog

def words : List String := ["אמר", "רבא", "ותסברא", "(שמות", "יב,", "מח)", "המול", "לו", "כל", "זכר", "אמר", "רחמנא", "ואז", "יקרב", "לעשותו", "והאי", "לאו", "בר", "מהילא", "הוא", "אלא", "הכא", "במאי", "עסקינן", "כגון", "שחלצתו", "חמה"]

abbrev delays (fit circumcised : Bool) := fit && !circumcised

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 5 = ["והאי", "לאו", "בר", "מהילא", "הוא"]) ∧
    (delays false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 3 = ["כגון", "שחלצתו", "חמה"]) ∧
    (delays f c = true ↔ f = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.HeatReleasedPatient
