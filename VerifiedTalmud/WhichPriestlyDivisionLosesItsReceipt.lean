import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:4. Rava places both receipts during the watch of Joiarib. Rabbi Yehuda requires the money held by Jedaiah to follow the offering. The Sages move the offering to Jedaiah instead. For each item compare whether it moves under the two rulings. -/
namespace Talmud.WhichPriestlyDivisionLosesItsReceipt
open Catalog

def words : List String := ["אמר", "רבא", "הכא", "במאי", "עסקינן", "דיהיב", "אשם", "ליהויריב", "במשמרתו", "דיהויריב", "וכסף", "לידעיה", "במשמרתו", "דיהויריב", "ר'", "יהודה", "סבר", "כיון", "דלאו", "משמרת", "דידעיה", "היא", "לידעיה", "קנסינן", "ליה", "הלכך", "יחזיר", "כסף", "אצל", "אשם", "ורבנן", "סברי", "שלא", "כדין", "הוא", "עבוד", "בני", "יהויריב", "דקיבלו", "אשם", "מקמי", "כסף", "הלכך", "לדידהו", "קנסינן", "להו", "ויחזור", "אשם", "אצל", "כסף"]

inductive Watch where | jehoiarib | jedaiah deriving DecidableEq
open Watch
abbrev finalHolder (yehuda : Bool) := if yehuda then jehoiarib else jedaiah
abbrev moves (yehuda money : Bool) := finalHolder yehuda ≠ (if money then jedaiah else jehoiarib)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["ר'", "יהודה"]) else
  if p = «yehoyariv» then decide ((words.drop 7).take 1 = ["ליהויריב"]) else
  if p = «watch-of-jedaiah» then decide ((words.drop 11).take 1 = ["לידעיה"]) else
  false

theorem textualCase  :
    (inPassage «yehoyariv» = true ∧
     inPassage «watch-of-jedaiah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "הכא", "במאי", "עסקינן"] ∧
     (words.drop 14).take 8 = ["ר'", "יהודה", "סבר", "כיון", "דלאו", "משמרת", "דידעיה", "היא"] ∧
     (words.drop 25).take 5 = ["הלכך", "יחזיר", "כסף", "אצל", "אשם"]) ∧
    (moves true true ∧ ¬ moves true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «yehoyariv» = true ∧
     inPassage «watch-of-jedaiah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 12 = ["ורבנן", "סברי", "שלא", "כדין", "הוא", "עבוד", "בני", "יהויריב", "דקיבלו", "אשם", "מקמי", "כסף"] ∧
     (words.drop 46).take 4 = ["ויחזור", "אשם", "אצל", "כסף"]) ∧
    (moves false m ↔ ¬ moves true m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WhichPriestlyDivisionLosesItsReceipt
