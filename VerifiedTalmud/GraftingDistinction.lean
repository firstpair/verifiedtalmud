import VerifiedTalmud.Catalog
/-! 43b:5–6. Exclude cases already accounted for by the original young vine. The test identifies candidates only. Add Rabbi Abahu’s objection as a further condition of separate status. This is a screening test, not a final resolution. -/
namespace Talmud.GraftingDistinction
open Catalog

def paragraph5 : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "כרם", "כמשמעו", "לא", "חילל", "ולא", "חיללו", "פרט", "למבריך", "ולמרכיב", "והא", "אנן", "תנן", "אחד", "הנוטע", "ואחד", "המבריך", "ואחד", "המרכיב", "אמר", "רבי", "זירא", "אמר", "רב", "חסדא", "לא", "קשיא", "כאן", "בהרכבת", "איסור", "כאן", "בהרכבת", "היתר"]
def paragraph6 : List String := ["האי", "הרכבת", "היתר", "היכי", "דמי", "אילימא", "ילדה", "בילדה", "תיפוק", "לי'", "דבעי", "מיהדר", "משום", "ילדה", "ראשונה", "אלא", "ילדה", "בזקינה", "והאמר", "רבי", "אבהו", "ילדה", "שסיבכה", "בזקינה", "בטלה", "ילדה", "בזקינה", "ואין", "בה", "דין", "ערלה"]

def words : List String := paragraph5 ++ paragraph6
abbrev independent (permitted existing : Bool) := permitted && !existing

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 28).take 1 = ["חסדא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 57).take 1 = ["אבהו"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 31).take 6 = ["כאן", "בהרכבת", "איסור", "כאן", "בהרכבת", "היתר"] ∧
     (words.drop 45).take 7 = ["תיפוק", "לי'", "דבעי", "מיהדר", "משום", "ילדה", "ראשונה"]) ∧
    (independent true e ≠ independent false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p e separate : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 58).take 6 = ["ילדה", "שסיבכה", "בזקינה", "בטלה", "ילדה", "בזקינה"]) ∧
    ((independent p e && separate) = true ↔ p = true ∧ e = false ∧ separate = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> cases separate <;> decide

end Talmud.GraftingDistinction
