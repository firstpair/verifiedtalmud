import VerifiedTalmud.Catalog
/-! 36a:16. The flags mark sun and rain; trapping is not intended. One may cover it from sun or rain provided he does not intend to trap. The flags mark sun and rain. The case there has honey in the hive; still, intending to trap forbids covering. -/
namespace Talmud.BeesUnderTheMat
open Catalog

def words : List String := ["תא", "שמע", "פורסין", "מחצלת", "על", "גבי", "כורת", "דבורים", "בשבת", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "ובלבד", "שלא", "יתכוין", "לצוד", "התם", "נמי", "דאיכא", "דבש"]

abbrev mayCover (sun rain intendsTrap : Bool) : Bool := (sun || rain) && !intendsTrap

theorem textualCase (s r : Bool) :
    ((words.drop 9).take 10 = ["בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "ובלבד", "שלא", "יתכוין", "לצוד"]) ∧
    (mayCover s r false = (s || r)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    ((words.drop 19).take 4 = ["התם", "נמי", "דאיכא", "דבש"]) ∧
    (mayCover s r true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.BeesUnderTheMat
