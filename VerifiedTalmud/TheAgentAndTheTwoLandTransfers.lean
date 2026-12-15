import VerifiedTalmud.Catalog
/-! 169b:10–11. The original seller gives no guarantee and there is no separate undertaking by the agent yet. Test only the allocation of guarantees. The agent buys for himself and resells to the woman with a guarantee. Distinguish the two transactions. -/
namespace Talmud.TheAgentAndTheTwoLandTransfers
open Catalog

def paragraph10 : List String := ["ההיא", "איתתא", "דיהבה", "ליה", "זוזי", "לההוא", "גברא", "למיזבן", "לה", "ארעא", "אזל", "זבן", "לה", "שלא", "באחריות", "אתיא", "לקמיה", "דרב", "נחמן"]
def paragraph11 : List String := ["אמר", "ליה", "לתקוני", "שדרתיך", "ולא", "לעוותי", "זיל", "זבנה", "מיניה", "שלא", "באחריות", "והדר", "זבנה", "ניהלה", "באחריות:"]

def words : List String := paragraph10 ++ paragraph11
abbrev corrected (sellerGuarantees agentGuarantees : Bool) := !sellerGuarantees && agentGuarantees

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 5 = ["אזל", "זבן", "לה", "שלא", "באחריות"] ∧
     (words.drop 21).take 4 = ["לתקוני", "שדרתיך", "ולא", "לעוותי"]) ∧
    (corrected false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 25).take 9 = ["זיל", "זבנה", "מיניה", "שלא", "באחריות", "והדר", "זבנה", "ניהלה", "באחריות:"]) ∧
    (corrected false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheAgentAndTheTwoLandTransfers
