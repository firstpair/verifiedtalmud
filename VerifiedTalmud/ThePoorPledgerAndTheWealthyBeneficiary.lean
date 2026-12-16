import VerifiedTalmud.Catalog
/-! 17b:1–3. Restrict the offering comparison to the stated poor pledger. The means of the person whose offering is pledged also matter. For a poor pledger the valuation example grants the reduced amount even for a wealthy subject. The offering comparison excludes precisely that extension. -/
namespace Talmud.ThePoorPledgerAndTheWealthyBeneficiary
open Catalog

def paragraph1 : List String := ["חדא", "אמצורע", "עני", "ומדירו", "עני", "וחדא", "למעוטי", "מצורע", "עשיר", "ומדירו", "עני"]
def paragraph2 : List String := ["סלקא", "דעתך", "אמינא", "הואיל", "ואיתרבו", "איתרבו", "קמ\"ל"]
def paragraph3 : List String := ["לפי", "שמצינו", "בערכין", "עני", "שהעריך", "את", "העשיר", "נותן", "ערך", "עני", "יכול", "אף", "זה", "כן", "ת\"ל", "אם", "דל", "הוא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev reduced112 (offering poorPledger poorSubject : Bool) := poorPledger && (!offering || poorSubject)

theorem textualCase (p : Bool) :
    ((words.drop 1).take 4 = ["אמצורע", "עני", "ומדירו", "עני"] ∧
     (words.drop 6).take 5 = ["למעוטי", "מצורע", "עשיר", "ומדירו", "עני"]) ∧
    (reduced112 true true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 21).take 7 = ["עני", "שהעריך", "את", "העשיר", "נותן", "ערך", "עני"] ∧
     (words.drop 28).take 8 = ["יכול", "אף", "זה", "כן", "ת\"ל", "אם", "דל", "הוא"]) ∧
    (reduced112 false true p ≠ reduced112 true true p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePoorPledgerAndTheWealthyBeneficiary
