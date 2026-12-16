import VerifiedTalmud.Catalog
/-! 27b:3. In the initial narrow reading only the direct case is covered. The baraita reads any blemish to include indirect causation while retaining the direct case. -/
namespace Talmud.IndirectBlemishAndTheQuantifier
open Catalog

def words : List String := ["ומנא", "תימרא", "דגרמא", "אסור", "דתניא", "(ויקרא", "כב,", "כא)", "מום", "לא", "יהיה", "בו", "אין", "לי", "אלא", "שלא", "יהיה", "בו", "מום", "מניין", "שלא", "יגרום", "לו", "על", "ידי", "דבר", "אחר", "שלא", "יביא", "בצק", "או", "דבלה", "ויניח", "לו", "על", "גבי", "האזן", "כדי", "שיבא", "הכלב", "ויטלנו", "ת\"ל", "(ויקרא", "כב,", "כא)", "כל", "מום", "אמר", "מום", "ואמר", "כל", "מום:"]

abbrev scope530 (inclusive direct : Bool) := direct || inclusive

theorem textualCase (d : Bool) :
    ((words.drop 19).take 8 = ["מניין", "שלא", "יגרום", "לו", "על", "ידי", "דבר", "אחר"]) ∧
    (scope530 false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 47).take 5 = ["אמר", "מום", "ואמר", "כל", "מום:"]) ∧
    (scope530 true d = true ∧ (scope530 false d ≠ scope530 true d ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.IndirectBlemishAndTheQuantifier
