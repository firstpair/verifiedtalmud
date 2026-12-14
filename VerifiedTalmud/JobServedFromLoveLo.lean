import VerifiedTalmud.Catalog
/-! 31a:3–5. Rabbi Yehoshua ben Hyrcanus taught that Job served God from love. The first flag says lo is spelled with an alef, the second that the Gemara has reached its conclusion. At first, lo with an alef is taken to have the single meaning “not”. “In all their affliction He was lo afflicted” is spelled with an alef yet must mean “to Him”, since the angel saved them. So lo with an alef has two possible meanings. -/
namespace Talmud.JobServedFromLoveLo
open Catalog

def paragraph3 : List String := ["בו", "ביום", "דרש", "רבי", "יהושע", "בן", "הורקנוס", "שלא", "עבד", "איוב", "כו'", "וליחזי", "האי", "לא", "אי", "בלמ\"ד", "אל\"ף", "כתיב", "לא", "הוא", "אי", "בלמ\"ד", "וי\"ו", "כתיב", "לו", "הוא"]
def paragraph4 : List String := ["וכל", "היכא", "דכתיב", "בלמ\"ד", "אל\"ף", "לא", "הוא", "אלא", "מעתה", "(ישעיהו", "סג,", "ט)", "בכל", "צרתם", "לא", "צר", "דכתיב", "בלמ\"ד", "אל\"ף", "הכי", "נמי", "דלא", "הוא"]
def paragraph5 : List String := ["וכ\"ת", "ה\"נ", "והכתיב", "ומלאך", "פניו", "הושיעם", "אלא", "(לאו)", "משמע", "הכי", "ומשמע", "הכי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev readings (spelledWithAlef concluded : Bool) : Nat := if spelledWithAlef then (if concluded then 2 else 1) else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hyrcanus» then decide ((words.drop 2).take 5 = ["דרש", "רבי", "יהושע", "בן", "הורקנוס"]) else
  if p = «job-of-uz» then decide ((words.drop 7).take 3 = ["שלא", "עבד", "איוב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hyrcanus» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 17).take 3 = ["כתיב", "לא", "הוא"]) ∧
    (readings true false = 1 ∧ readings false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hyrcanus» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 57).take 4 = ["משמע", "הכי", "ומשמע", "הכי"]) ∧
    (readings true true = 2 ∧ readings false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JobServedFromLoveLo
