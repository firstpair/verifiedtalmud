import VerifiedTalmud.Catalog
/-! 116a:2–3. Only when the argument returns to “what is common”; otherwise only a leniency or stringency refutes. From two sources any difference refutes; from one it does not. The flags mark the roots being forbidden and the seeds having been permitted before rooting. Together they give diverse kinds a time of fitness. Rav Adda bar Ahava is not linked: the catalog has two entries for the name. -/
namespace Talmud.RefutingFromThreeSources
open Catalog

def paragraph2 : List String := ["חדא", "מתלת", "אי", "הדר", "דינא", "ואתי", "במה", "הצד", "פרכינן", "כל", "דהו", "ואי", "לא", "קולא", "וחומרא", "פרכינן", "כל", "דהו", "לא", "פרכינן"]
def paragraph3 : List String := ["ולפרוך", "מה", "לכלאי", "הכרם", "שכן", "לא", "היתה", "להן", "שעת", "הכושר", "אמר", "רב", "אדא", "בר", "אהבה", "זאת", "אומרת", "כלאי", "הכרם", "עיקרן", "נאסר", "והיתה", "להן", "שעת", "הכושר", "קודם", "השרשה"]

def words : List String := paragraph2 ++ paragraph3
abbrev anyDifferenceRefutes (sources : Nat) (viaCommonFeature : Bool) : Bool := sources == 2 || (sources == 3 && viaCommonFeature)
abbrev hadFitTime (rootsForbidden fitBeforeRooting : Bool) : Bool := rootsForbidden && fitBeforeRooting

theorem textualCase  :
    ((words.drop 0).take 11 = ["חדא", "מתלת", "אי", "הדר", "דינא", "ואתי", "במה", "הצד", "פרכינן", "כל", "דהו"]) ∧
    (anyDifferenceRefutes 3 true = true ∧ anyDifferenceRefutes 3 false = false ∧ anyDifferenceRefutes 2 false = true ∧ anyDifferenceRefutes 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r f : Bool) :
    ((words.drop 37).take 10 = ["כלאי", "הכרם", "עיקרן", "נאסר", "והיתה", "להן", "שעת", "הכושר", "קודם", "השרשה"]) ∧
    (hadFitTime r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.RefutingFromThreeSources
