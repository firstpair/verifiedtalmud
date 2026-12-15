import VerifiedTalmud.Catalog
/-! 51a:2–3. Count additional opportunities as exposure times extra time. Each opportunity has equal weight. Model rare merchant errors as fewer seller claims than buyer claims. Assume a positive extension. -/
namespace Talmud.LodMerchantsAndTheLongerWindow
open Catalog

def paragraph2 : List String := ["אלא", "אי", "אמרת", "מוכר", "נמי", "כלוקח", "דמי", "מאי", "נפקא", "להו", "מינה", "כי", "היכי", "דעבדי", "ליה", "רבנן", "תקנתא", "ללוקח", "הכי", "נמי", "עבדי", "ליה", "רבנן", "תקנתא", "למוכר"]
def paragraph3 : List String := ["תגרי", "לוד", "לא", "שכיח", "דטעו"]

def words : List String := paragraph2 ++ paragraph3
abbrev favorsShort (buyer seller extension : Nat) := seller * extension < buyer * extension

theorem textualCase (n t : Nat) :
    ((words.drop 11).take 14 = ["כי", "היכי", "דעבדי", "ליה", "רבנן", "תקנתא", "ללוקח", "הכי", "נמי", "עבדי", "ליה", "רבנן", "תקנתא", "למוכר"]) ∧
    (¬ favorsShort n n t) := by
  refine ⟨by decide, ?_⟩
  simp [favorsShort]

theorem consequence (b s t : Nat) :
    ((words.drop 25).take 5 = ["תגרי", "לוד", "לא", "שכיח", "דטעו"]) ∧
    (favorsShort b s (t+1) ↔ s < b) := by
  refine ⟨by decide, ?_⟩
  simp [favorsShort]

end Talmud.LodMerchantsAndTheLongerWindow
