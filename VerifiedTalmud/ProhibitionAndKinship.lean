import VerifiedTalmud.Catalog
/-! 92a:17–18. A true flag marks a union forbidden by a plain prohibition. The second flag marks a prohibition arising from kinship. A bare prohibition is not enough. -/
namespace Talmud.ProhibitionAndKinship
open Catalog

def paragraph17 : List String := ["ת\"ר", "זו", "דברי", "ר\"ע", "שהיה", "אומר", "אין", "קדושין", "תופסין", "בחייבי", "לאוין", "אבל", "חכמים", "אומרים", "אין", "ממזר", "מיבמה", "ולימא", "אין", "ממזר", "מחייבי", "לאוין"]
def paragraph18 : List String := ["האי", "תנא", "הך", "תנא", "דר\"ע", "הוא", "דאמר", "מחייבי", "לאוין", "דשאר", "הוי", "ממזר", "מחייבי", "לאוין", "גרידי", "לא", "הוי", "ממזר", "אמר", "רב", "יהודה"]

def words : List String := paragraph17 ++ paragraph18
abbrev takesEffect (prohibition : Bool) := !prohibition
abbrev mamzer (prohibition kin : Bool) := prohibition && kin

theorem textualCase (p : Bool) :
    ((words.drop 6).take 5 = ["אין", "קדושין", "תופסין", "בחייבי", "לאוין"]) ∧
    (takesEffect p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p k : Bool) :
    ((words.drop 29).take 11 = ["מחייבי", "לאוין", "דשאר", "הוי", "ממזר", "מחייבי", "לאוין", "גרידי", "לא", "הוי", "ממזר"]) ∧
    (mamzer p k = true ↔ p = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

end Talmud.ProhibitionAndKinship
