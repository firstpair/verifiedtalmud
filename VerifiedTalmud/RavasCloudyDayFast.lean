import VerifiedTalmud.Catalog
/-! 32b:6. Cloud cover prevents a decree even if it would otherwise have been planned. The cloud blocking prayer is the stated obstacle. Removing that obstacle leaves the independent decision open. -/
namespace Talmud.RavasCloudyDayFast
open Catalog

def words : List String := ["רבא", "לא", "גזר", "תעניתא", "ביומא", "דעיבא", "משום", "שנא'", "(איכה", "ג,", "מד)", "סכותה", "בענן", "לך", "מעבור", "תפלה:"]

abbrev decree (cloudy otherwisePlanned : Bool) := otherwisePlanned && !cloudy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["רבא", "לא", "גזר", "תעניתא", "ביומא", "דעיבא"]) ∧
    (decree true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["סכותה", "בענן", "לך", "מעבור", "תפלה:"]) ∧
    (decree false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavasCloudyDayFast
