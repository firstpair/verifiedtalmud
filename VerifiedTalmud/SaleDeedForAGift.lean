import VerifiedTalmud.Catalog
/-! 51b:1–3. The flags mark a deed written as a sale and a recipient who is his wife. Rabbi Abba, Rabbi Abbahu and the great Sages of the generation: he meant a gift and wrote “sale” to strengthen her. A man does not make himself “servant to the lender”, so his loan from his slave or wife was a pretext to reveal their money. The flags mark a loan from a dependent and that reason; the sale to a wife lacks it. -/
namespace Talmud.SaleDeedForAGift
open Catalog

def paragraph1 : List String := ["ובעל", "אוכל", "פירות", "ברם", "רבי", "אבא", "ורבי", "אבהו", "וכל", "גדולי", "הדור", "אמרו", "במתנה", "בקש", "ליתנו", "לה", "ולמה", "כתב", "לה", "לשום", "מכר", "כדי", "ליפות", "את", "כחה"]
def paragraph2 : List String := ["מיתיבי", "לוה", "מן", "העבד", "ושחררו", "מן", "האשה", "וגרשה", "אין", "להן", "עליו", "כלום", "מאי", "טעמא", "לאו", "משום", "דאמרי", "לגלויי", "זוזי", "הוא", "דבעא"]
def paragraph3 : List String := ["שאני", "התם", "דלא", "לישוי", "איניש", "עבד", "לוה", "לאיש", "מלוה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev byGift (writtenAsSale toWife : Bool) := writtenAsSale && toWife
abbrev pretext (loanFromDependent avoidsServitude : Bool) := loanFromDependent && avoidsServitude

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 3).take 3 = ["ברם", "רבי", "אבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 3 = ["ורבי", "אבהו", "וכל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 12).take 4 = ["במתנה", "בקש", "ליתנו", "לה"]) ∧
    (byGift true w = w ∧ byGift false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 48).take 7 = ["דלא", "לישוי", "איניש", "עבד", "לוה", "לאיש", "מלוה"]) ∧
    (pretext true a = a ∧ pretext false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SaleDeedForAGift
