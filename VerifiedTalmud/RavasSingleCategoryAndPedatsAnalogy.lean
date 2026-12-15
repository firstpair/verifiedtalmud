import VerifiedTalmud.Catalog
/-! 44b:2–3. Hall means the Sanctuary itself. False means the area between porch and altar. Inner selects the innermost rite. Keep Pedat’s derivation separate from Rava’s classification. Count the explicit repeated term in the supplied text. -/
namespace Talmud.RavasSingleCategoryAndPedatsAnalogy
open Catalog

def paragraph2 : List String := ["והא", "איכא", "הא", "מעלה", "דאילו", "מהיכל", "פרשי", "בין", "בקדושה", "דידיה", "בין", "בקדושה", "דלפני", "ולפנים", "ואילו", "מבין", "האולם", "ולמזבח", "לא", "פרשי", "אלא", "בקדושה", "דהיכל", "אמר", "רבא", "שם", "פרישה", "אחת", "היא"]
def paragraph3 : List String := ["אמר", "מר", "כך", "פורשין", "בשעת", "מתן", "פר", "כהן", "משיח", "ופר", "העלם", "דבר", "של", "צבור", "ושעירי", "עבודת", "כוכבים", "מנא", "לן", "א\"ר", "פדת", "אתיא", "כפרה", "כפרה", "מיוה\"כ"]

def words : List String := paragraph2 ++ paragraph3
abbrev withdraw (hall inner : Bool) := hall || !inner
abbrev voices := («rava»,«rabbi-pedat»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 1 = ["רבא"]) else
  if p = «rabbi-pedat» then decide ((words.drop 49).take 1 = ["פדת"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 5).take 9 = ["מהיכל", "פרשי", "בין", "בקדושה", "דידיה", "בין", "בקדושה", "דלפני", "ולפנים"] ∧
     (words.drop 18).take 5 = ["לא", "פרשי", "אלא", "בקדושה", "דהיכל"] ∧
     (words.drop 23).take 6 = ["אמר", "רבא", "שם", "פרישה", "אחת", "היא"]) ∧
    (voices.1 = «rava» ∧ (withdraw true i ≠ withdraw false i ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 35).take 11 = ["פר", "כהן", "משיח", "ופר", "העלם", "דבר", "של", "צבור", "ושעירי", "עבודת", "כוכבים"] ∧
     (words.drop 48).take 6 = ["א\"ר", "פדת", "אתיא", "כפרה", "כפרה", "מיוה\"כ"]) ∧
    (voices.2 = «rabbi-pedat» ∧ «rava» ≠ «rabbi-pedat» ∧ (words.filter (· == "כפרה")).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasSingleCategoryAndPedatsAnalogy
