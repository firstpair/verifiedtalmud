import VerifiedTalmud.Catalog
/-! 4a:20–21. The first reconstruction of the mistaken ruling restricts bowing to an idol’s customary worship. A full bow in an atypical cult separates the readings. The alternative restricts the prohibition to full prostration. The mistaken tests agree exactly when customary worship and full prostration coincide. -/
namespace Talmud.BowingTwoErroneousLimits
open Catalog

def paragraph20 : List String := ["תנן", "יש", "עבודת", "כוכבים", "בתורה", "אבל", "המשתחוה", "פטור", "ואמאי", "המשתחוה", "הא", "כתיבא", "דכתיב", "לא", "תשתחוה", "לאל", "אחר"]
def paragraph21 : List String := ["דאמרי", "כי", "אסירא", "השתחויה", "כדרכה", "אבל", "שלא", "כדרכה", "שריא", "ואיב\"א", "דאמרי", "השתחויה", "גופה", "כדרכה", "הוא", "דאסיר", "דאית", "בה", "פשוט", "ידים", "ורגלים", "הא", "השתחויה", "דלית", "בה", "פשוט", "ידים", "ורגלים", "שריא"]

def words : List String := paragraph20 ++ paragraph21
def judgesForbid (byCult usualWorship fullProstration : Bool) :=
  if byCult then usualWorship else fullProstration

theorem textualCase  :
    ((words.drop 5).take 3 = ["אבל", "המשתחוה", "פטור"] ∧
     (words.drop 18).take 8 = ["כי", "אסירא", "השתחויה", "כדרכה", "אבל", "שלא", "כדרכה", "שריא"]) ∧
    (judgesForbid true false true = false ∧ judgesForbid false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (usual full : Bool) :
    ((words.drop 33).take 5 = ["דאית", "בה", "פשוט", "ידים", "ורגלים"] ∧
     (words.drop 38).take 8 = ["הא", "השתחויה", "דלית", "בה", "פשוט", "ידים", "ורגלים", "שריא"]) ∧
    (judgesForbid true usual full = judgesForbid false usual full ↔ usual = full) := by
  refine ⟨by decide, ?_⟩
  cases usual <;> cases full <;> decide

end Talmud.BowingTwoErroneousLimits
