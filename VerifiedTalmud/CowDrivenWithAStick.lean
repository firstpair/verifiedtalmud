import VerifiedTalmud.Catalog
/-! 99a:6–8. The flags record that the cow left the lender’s domain, that the borrower’s courtyard lies inside the lender’s, and that the baraita is read as Rav Ashi reads it. For Rav, leaving the lender’s domain is enough. Rav Ashi limits the baraita to a borrower whose courtyard lies inside the lender’s, so that the cow surely goes there. -/
namespace Talmud.CowDrivenWithAStick
open Catalog

def paragraph6 : List String := ["דאיתמר", "השאילני", "פרתך", "וא\"ל", "ביד", "מי", "וא\"ל", "הכישה", "במקל", "ותבא", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "כיון", "שיצאת", "מרשות", "משאיל", "ומתה", "חייב"]
def paragraph7 : List String := ["נימא", "מסייע", "ליה", "השאילני", "פרתך", "ואמר", "ליה", "ביד", "מי", "ואמר", "ליה", "הכישה", "במקל", "והיא", "תבא", "כיון", "שיצאת", "מרשות", "משאיל", "ומתה", "חייב"]
def paragraph8 : List String := ["אמר", "רב", "אשי", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "חצרו", "של", "שואל", "לפנים", "מחצרו", "של", "משאיל", "דכי", "משלחה", "לה", "ודאי", "להתם", "אזלא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev borrowerLiable (leftLender innerCourt ashiReading : Bool) := leftLender && (!ashiReading || innerCourt)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 5 = ["אמר", "רב", "נחמן", "אמר", "רבה"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 14).take 5 = ["רבה", "בר", "אבוה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 16).take 4 = ["אבוה", "אמר", "רב", "כיון"]) else
  if p = «rav-ashi» then decide ((words.drop 46).take 4 = ["אמר", "רב", "אשי", "הכא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 17).take 4 = ["אמר", "רב", "כיון", "שיצאת"]) ∧
    (borrowerLiable true i false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 52).take 9 = ["כגון", "שהיתה", "חצרו", "של", "שואל", "לפנים", "מחצרו", "של", "משאיל"]) ∧
    (borrowerLiable true true true = true ∧ borrowerLiable true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CowDrivenWithAStick
