import VerifiedTalmud.Catalog
/-! 37a:6–7. For the two unplanned cases in the baraita, encode immediate permission as zero months. Rabba explains the disagreement through differing concerns after the event. Model only the legal timing, without a medical assumption. -/
namespace Talmud.WaitingWithoutAdvanceNotice
open Catalog

def paragraph6 : List String := ["וכי", "תימא", "כל", "ממילא", "לא", "א\"ר", "יוסי", "הרי", "אנוסה", "ומפותה", "דממילא", "ותניא", "אנוסה", "ומפותה", "צריכות", "להמתין", "ג'", "חדשים", "דברי", "ר'", "יהודה", "ר'", "יוסי", "מתיר", "ליארס", "ולינשא", "מיד"]
def paragraph7 : List String := ["אלא", "אמר", "רבה", "קסבר", "ר'", "יוסי", "אשה", "מזנה", "מתהפכת", "כדי", "שלא", "תתעבר", "ואידך", "חיישי'", "שמא", "לא", "נהפכה", "יפה", "יפה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev waitMonths (yosei : Bool) : Nat := if yosei then 0 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 29).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 15 = ["אנוסה", "ומפותה", "צריכות", "להמתין", "ג'", "חדשים", "דברי", "ר'", "יהודה", "ר'", "יוסי", "מתיר", "ליארס", "ולינשא", "מיד"]) ∧
    (waitMonths false = waitMonths true + 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 27).take 6 = ["אלא", "אמר", "רבה", "קסבר", "ר'", "יוסי"] ∧
     (words.drop 39).take 7 = ["ואידך", "חיישי'", "שמא", "לא", "נהפכה", "יפה", "יפה:"]) ∧
    ((waitMonths true ≤ n ∧ n < waitMonths false) ↔ n < 3) := by
  refine ⟨by decide, ?_⟩
  change (0 ≤ n ∧ n < 3) ↔ n < 3; omega

end Talmud.WaitingWithoutAdvanceNotice
