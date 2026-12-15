import VerifiedTalmud.Catalog
/-! 174b:16. Hold present lack of assets fixed. Distinguish assets existing at inception and later ruined from the proposed special undertaking of a father for his son. The two offered grounds are sufficient within the model. Only the absence of prior assets makes the second ground decisive. -/
namespace Talmud.PriorAssetsAndTheFathersGuarantee
open Catalog

def words : List String := ["איבעית", "אימא", "מיהוי", "הוה", "ליה", "ואישתדוף", "ואיבעית", "אימא", "אבא", "לגבי", "בריה", "שעבודי", "משעבד", "נפשיה"]

abbrev binding75 (prior fatherException : Bool) := prior || fatherException

theorem textualCase  :
    ((words.drop 2).take 4 = ["מיהוי", "הוה", "ליה", "ואישתדוף"] ∧
     (words.drop 8).take 6 = ["אבא", "לגבי", "בריה", "שעבודי", "משעבד", "נפשיה"]) ∧
    (binding75 true false = true ∧ binding75 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 6).take 8 = ["ואיבעית", "אימא", "אבא", "לגבי", "בריה", "שעבודי", "משעבד", "נפשיה"]) ∧
    ((binding75 p true ≠ binding75 p false) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriorAssetsAndTheFathersGuarantee
