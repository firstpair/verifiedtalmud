import VerifiedTalmud.Catalog
/-! 62a:2–3. Represent the proposed prohibition alone by the absence of both clearance and the specified penalty. Test the logical effect of requiring at least one of the two explicit outcomes. No assumption about the actual facts is made. -/
namespace Talmud.ConditionalThirdAlternative
open Catalog

def paragraph2 : List String := ["בשלמא", "לרבי", "חנינא", "בן", "גמליאל", "היינו", "דכתיב", "(במדבר", "ה,", "יט)", "אם", "לא", "שכב", "איש", "אותך", "ואם", "לא", "שטית", "טומאה", "תחת", "אישך", "הנקי", "אלא", "לרבי", "מאיר", "חנקי", "מיבעי", "ליה", "אמר", "ר'", "תנחום", "הנקי", "כתיב"]
def paragraph3 : List String := ["בשלמא", "לר'", "מאיר", "היינו", "דכתיב", "הנקי", "אלא", "לרבי", "חנינא", "ב\"ג", "למה", "לי", "אצטריך", "סד\"א", "אם", "לא", "שכב", "איש", "הנקי", "ואם", "שכב", "לא", "הנקי", "ולא", "חנקי", "אלא", "איסורא", "בעלמא", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3
abbrev intermediate (cleared penalized : Bool) := !cleared && !penalized

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 2).take 1 = ["חנינא"]) else
  if p = «rabbi-meir» then decide ((words.drop 24).take 1 = ["מאיר"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 54).take 7 = ["לא", "הנקי", "ולא", "חנקי", "אלא", "איסורא", "בעלמא"]) ∧
    ((c = false ∧ p ≠ true) ↔ intermediate c p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (c p : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 45).take 7 = ["אצטריך", "סד\"א", "אם", "לא", "שכב", "איש", "הנקי"]) ∧
    ((c = false → p = true) ↔ intermediate c p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.ConditionalThirdAlternative
