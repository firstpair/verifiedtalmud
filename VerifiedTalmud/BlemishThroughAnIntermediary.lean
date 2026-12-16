import VerifiedTalmud.Catalog
/-! 34a:1. The basic prohibition already covers direct action. The baraita gives an arranged intermediary the same status as direct action. Accidents fall outside this comparison. -/
namespace Talmud.BlemishThroughAnIntermediary
open Catalog

def words : List String := ["אלא", "שלא", "יתן", "בו", "מום", "מנין", "שלא", "יביא", "דבילה", "ובצק", "ויניחנה", "על", "האוזן", "כדי", "שיבא", "כלב", "ויאכלנה", "ת\"ל", "כל", "מום", "אחד", "מום", "ואחד", "כל", "מום"]

abbrev prohibited536 (direct arranged : Bool) := direct || arranged

theorem textualCase (a : Bool) :
    ((words.drop 0).take 5 = ["אלא", "שלא", "יתן", "בו", "מום"]) ∧
    (prohibited536 true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    ((words.drop 20).take 5 = ["אחד", "מום", "ואחד", "כל", "מום"]) ∧
    (prohibited536 d false = prohibited536 false d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BlemishThroughAnIntermediary
