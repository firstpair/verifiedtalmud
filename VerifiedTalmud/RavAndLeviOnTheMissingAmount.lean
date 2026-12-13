import VerifiedTalmud.Catalog
/-! 41a:13. Given an unauthorized use, only a case with no diminution separates the requirement of loss from the alternative. Without the underlying use, neither modeled trigger applies. If Rav is taken to apply the trigger while the other position does not, the case would have to combine use without diminution and assignment of the no-loss view to Rav. This tests the proposed identification without assuming it was accepted. -/
namespace Talmud.RavAndLeviOnTheMissingAmount
open Catalog

def words : List String := ["איתמר", "רב", "ולוי", "חד", "אמר", "שליחות", "יד", "צריכה", "חסרון", "וחד", "אמר", "שליחות", "יד", "אינה", "צריכה", "חסרון", "תסתיים", "דרב", "הוא", "דאמר", "שליחות", "יד", "אינה", "צריכה", "חסרון", "דתניא", "רועה", "שהיה", "רועה", "עדרו", "והניח", "עדרו", "ובא", "לעיר", "ובא", "זאב", "וטרף", "ובא", "ארי", "ודרס", "פטור", "הניח", "מקלו", "ותרמילו", "עליה", "חייב"]

def trigger (needsLoss used loss : Bool) := used && (!needsLoss || loss)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "ולוי"]) else
  if p = «levi-b-sisi» then decide ((words.drop 2).take 1 = ["ולוי"]) else
  false

theorem textualCase (u d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 3).take 6 = ["חד", "אמר", "שליחות", "יד", "צריכה", "חסרון"] ∧
     (words.drop 9).take 7 = ["וחד", "אמר", "שליחות", "יד", "אינה", "צריכה", "חסרון"]) ∧
    (trigger true u d ≠ trigger false u d ↔ u = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases d <;> decide

theorem consequence (r u d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 16).take 9 = ["תסתיים", "דרב", "הוא", "דאמר", "שליחות", "יד", "אינה", "צריכה", "חסרון"] ∧
     (words.drop 1).take 4 = ["רב", "ולוי", "חד", "אמר"]) ∧
    ((trigger r u d = true ∧ trigger (!r) u d = false) ↔ r = false ∧ u = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> cases d <;> decide

end Talmud.RavAndLeviOnTheMissingAmount
