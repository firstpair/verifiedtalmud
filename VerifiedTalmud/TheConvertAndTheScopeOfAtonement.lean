import VerifiedTalmud.Catalog
/-! 8b:13. Model Rabbi Eliezer ben Yaakov’s inclusion without assigning a numbered identity. The convert’s offering enables entry into the congregation. Distinguish the primary purpose of permitting sacrificial meat from enabling entry, within the contrast at issue. -/
namespace Talmud.TheConvertAndTheScopeOfAtonement
open Catalog

def words : List String := ["ר\"א", "בן", "יעקב", "אומר", "גר", "מחוסר", "כו':", "ות\"ק", "מאי", "טעמא", "לא", "תני", "גר", "כי", "קתני", "מדעם", "דמישרי", "למיכל", "בקדשים", "גר", "כי", "קא", "מייתי", "קרבן", "לאכשורי", "נפשיה", "למיעל", "בקהל"]

abbrev included (expanded permitsMeat enablesEntry : Bool) := permitsMeat || (expanded && enablesEntry)

theorem textualCase  :
    ((words.drop 0).take 6 = ["ר\"א", "בן", "יעקב", "אומר", "גר", "מחוסר"]) ∧
    (included true false true = true ∧ included false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m e : Bool) :
    ((words.drop 13).take 6 = ["כי", "קתני", "מדעם", "דמישרי", "למיכל", "בקדשים"] ∧
     (words.drop 24).take 4 = ["לאכשורי", "נפשיה", "למיעל", "בקהל"]) ∧
    (included false m e = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.TheConvertAndTheScopeOfAtonement
