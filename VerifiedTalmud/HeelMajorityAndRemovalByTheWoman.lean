import VerifiedTalmud.Catalog
/-! 102a:17–18. Track who removed the decisive portion with other conditions fixed. Apply the answer identifying the two measures for this rite. -/
namespace Talmud.HeelMajorityAndRemovalByTheWoman
open Catalog

def paragraph17 : List String := ["טעמא", "דשמט", "הוא", "הא", "שמטה", "היא", "חליצתה", "כשרה", "רוב", "הרגל", "אין", "רוב", "העקב", "לא"]
def paragraph18 : List String := ["לא", "היינו", "רוב", "הרגל", "היינו", "רוב", "העקב", "ואמאי", "קרו", "ליה", "רוב", "הרגל", "דכולא", "חיילא", "דכרעא", "עליה", "דחיס"]

def words : List String := paragraph17 ++ paragraph18
abbrev valid (woman heel : Bool) := woman && heel

theorem textualCase (h : Bool) :
    ((words.drop 0).take 8 = ["טעמא", "דשמט", "הוא", "הא", "שמטה", "היא", "חליצתה", "כשרה"]) ∧
    (valid true h ≠ valid false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    ((words.drop 15).take 6 = ["היינו", "רוב", "הרגל", "היינו", "רוב", "העקב"]) ∧
    (valid w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HeelMajorityAndRemovalByTheWoman
