import VerifiedTalmud.Catalog
/-! 6a:7–8. The first flag says her husband is a priest, the second that she was raped. She becomes forbidden to him, and the Gemara builds an inference on her. A raped woman is entirely permitted to an Israelite husband, so the case gives no prohibition to carry over. -/
namespace Talmud.RapedPriestsWifeAndTheHalalBrother
open Catalog

def paragraph7 : List String := ["אלא", "אשת", "כהן", "שנאנסה", "ומת", "ויש", "לו", "אח", "חלל", "לא", "תתיבם", "אם", "נאסרה", "במותר", "לה", "באסור", "לה", "לא", "כל", "שכן"]
def paragraph8 : List String := ["אונס", "בישראל", "מישרא", "שרי", "וגבי", "דהאי", "(מיהא)", "ליכא", "איסורא"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbiddenToHusband (priest raped : Bool) : Bool := priest && raped

theorem textualCase (r : Bool) :
    ((words.drop 1).take 10 = ["אשת", "כהן", "שנאנסה", "ומת", "ויש", "לו", "אח", "חלל", "לא", "תתיבם"]) ∧
    (forbiddenToHusband true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 20).take 4 = ["אונס", "בישראל", "מישרא", "שרי"]) ∧
    (forbiddenToHusband false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RapedPriestsWifeAndTheHalalBrother
