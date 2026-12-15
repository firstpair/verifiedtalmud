import VerifiedTalmud.Catalog
/-! 96a:1–3. Allocate the debt first to land value and cap the residual at the improvement. This models coverage of the debt before any separate compensation. Assume the purchaser has cash. Contrast ordinary recovery with a field specified as the sole source of repayment. -/
namespace Talmud.DebtPrincipalAndTheImprovedField
open Catalog

def paragraph1 : List String := ["הא", "דמסיק", "ביה", "כשיעור", "ארעא", "ושבחא", "הא", "דלא", "מסיק", "ביה", "אלא", "כשיעור", "ארעא"]
def paragraph2 : List String := ["אמר", "ליה", "הניחא", "למאן", "דאמר", "אי", "אית", "ליה", "זוזי", "ללוקח", "לא", "מצי", "מסלק", "ליה", "לבעל", "חוב", "שפיר", "אלא", "למ\"ד", "אי", "אית", "ליה", "זוזי", "ללוקח", "מצי", "מסלק", "ליה", "לבעל", "חוב", "לימא", "ליה", "אי", "הוו", "לי", "זוזי", "הוה", "מסלקינא", "לך", "מכוליה", "ארעא", "השתא", "הב", "לי", "גריוא", "דארעא", "שיעור", "שבחאי"]
def paragraph3 : List String := ["אמר", "ליה", "הכא", "במאי", "עסקינן", "כגון", "דשויה", "ניהליה", "אפותיקי", "דאמר", "ליה", "לא", "יהא", "לך", "פרעון", "אלא", "מזה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev reaches (land gain debt : Nat) := min gain (debt - land)
abbrev cashExit (ordinary designated cash : Bool) := ordinary && !designated && cash

theorem textualCase (l g : Nat) :
    ((words.drop 0).take 6 = ["הא", "דמסיק", "ביה", "כשיעור", "ארעא", "ושבחא"] ∧
     (words.drop 6).take 7 = ["הא", "דלא", "מסיק", "ביה", "אלא", "כשיעור", "ארעא"]) ∧
    (reaches l g (l+g) = g ∧ reaches l g l = 0) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (o : Bool) :
    ((words.drop 32).take 10 = ["אי", "אית", "ליה", "זוזי", "ללוקח", "מצי", "מסלק", "ליה", "לבעל", "חוב"] ∧
     (words.drop 71).take 6 = ["לא", "יהא", "לך", "פרעון", "אלא", "מזה:"]) ∧
    (cashExit o false true ≠ cashExit o true true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DebtPrincipalAndTheImprovedField
