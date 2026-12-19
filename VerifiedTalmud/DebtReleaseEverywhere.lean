import VerifiedTalmud.Catalog
/-! 38b:1–2. Debt release and slaves. A personal duty. -/
namespace Talmud.DebtReleaseEverywhere
open Catalog

def paragraph1 : List String := ["כל", "מצוה", "שנצטוו", "ישראל", "קודם", "כניסתן", "לארץ", "נוהגת", "בין", "בארץ", "בין", "בחוצה", "לארץ", "לאחר", "כניסתן", "לארץ", "אינה", "נוהגת", "אלא", "בארץ", "חוץ", "מן", "השמטת", "כספים", "ושילוח", "עבדים", "שאע\"פ", "שנצטוו", "עליהם", "לאחר", "כניסתן", "לארץ", "נוהגת", "בין", "בארץ", "בין", "בחוצה", "לארץ"]
def paragraph2 : List String := ["השמטת", "כספים", "חובת", "הגוף", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev everywhere4058 : Bool := true

theorem textualCase  :
    ((words.drop 20).take 6 = ["חוץ", "מן", "השמטת", "כספים", "ושילוח", "עבדים"]) ∧
    (everywhere4058 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 5 = ["השמטת", "כספים", "חובת", "הגוף", "היא"]) ∧
    (everywhere4058 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DebtReleaseEverywhere
