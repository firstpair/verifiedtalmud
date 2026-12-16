import VerifiedTalmud.Catalog
/-! 5a:13–14. Represent the baraita’s prior decree by retained mortality. Removing mortality fails its account under either political condition. The alternative interpretation of the promise is freedom from foreign domination. This models the objection alone. -/
namespace Talmud.SinaiAndTheEarlierDecree
open Catalog

def paragraph13 : List String := ["מיתיבי", "(דברים", "ה,", "כו)", "מי", "יתן", "והיה", "לבבם", "זה", "להם", "לבטל", "מהם", "מלאך", "המות", "א\"א", "שכבר", "נגזרה", "גזרה"]
def paragraph14 : List String := ["הא", "לא", "קיבלו", "ישראל", "את", "התורה", "אלא", "כדי", "שלא", "תהא", "אומה", "ולשון", "שולטת", "בהן", "שנאמר", "(דברים", "ה,", "כו)", "למען", "ייטב", "להם", "ולבניהם", "עד", "עולם"]

def words : List String := paragraph13 ++ paragraph14
abbrev promise139 (mortality foreignRule : Bool) := mortality && !foreignRule

theorem textualCase (r : Bool) :
    ((words.drop 10).take 8 = ["לבטל", "מהם", "מלאך", "המות", "א\"א", "שכבר", "נגזרה", "גזרה"]) ∧
    (promise139 false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 26).take 6 = ["שלא", "תהא", "אומה", "ולשון", "שולטת", "בהן"] ∧
     (words.drop 36).take 6 = ["למען", "ייטב", "להם", "ולבניהם", "עד", "עולם"]) ∧
    (promise139 true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SinaiAndTheEarlierDecree
