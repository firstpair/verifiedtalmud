import VerifiedTalmud.Catalog
/-! 112b:7–9. Model only the stated exclusions of a dispute over the agreed rate and a claim after the deadline. All other prerequisites are assumed. Holding the type of dispute fixed, crossing the deadline changes these two tests only outside a rate dispute. -/
namespace Talmud.WageClaimExceptions
open Catalog

def paragraph7 : List String := ["אי", "הכי", "אפי'", "קצץ", "נמי", "אלמה", "תניא", "אומן", "אומר", "שתים", "קצצת", "לי", "והלה", "אומר", "לא", "קצצתי", "לך", "אלא", "אחת", "המוציא", "מחבירו", "עליו", "הראיה", "קציצה", "ודאי", "מידכר", "דכירי", "ליה", "אינשי"]
def paragraph8 : List String := ["אי", "הכי", "אפי'", "עבר", "זמנו", "נמי", "אלמה", "תנן", "עבר", "זמנו", "אינו", "נשבע", "ונוטל", "חזקה", "אין", "בעל", "הבית", "עובר", "משום", "בל", "תלין"]
def paragraph9 : List String := ["והא", "אמרת", "בעל", "הבית", "טרוד", "בפועליו", "הוא", "הני", "מילי", "מקמיה", "דלימטייה", "זמן", "חיוביה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev survives (rateDispute pastDue : Bool) := !rateDispute && !pastDue

theorem textualCase (a b : Bool) :
    ((words.drop 23).take 6 = ["קציצה", "ודאי", "מידכר", "דכירי", "ליה", "אינשי"] ∧
     (words.drop 37).take 5 = ["עבר", "זמנו", "אינו", "נשבע", "ונוטל"]) ∧
    (survives a b = false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 42).take 8 = ["חזקה", "אין", "בעל", "הבית", "עובר", "משום", "בל", "תלין"] ∧
     (words.drop 59).take 4 = ["מקמיה", "דלימטייה", "זמן", "חיוביה"]) ∧
    (survives a false ≠ survives a true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WageClaimExceptions
