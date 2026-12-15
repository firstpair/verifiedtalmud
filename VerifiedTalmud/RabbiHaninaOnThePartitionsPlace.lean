import VerifiedTalmud.Catalog
/-! 94a:13–15. Reading 0 is “up to the place of the partition”, covering the whole courtyard; reading 1 is “about the place of the partition”, only the strip. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. Rabbi Eliezer holds that they are like the public domain, the Rabbis that they are not; the flags select Rabbi Eliezer’s view and mark an area beside the public domain. -/
namespace Talmud.RabbiHaninaOnThePartitionsPlace
open Catalog

def paragraph13 : List String := ["וכי", "תימא", "הכא", "נמי", "כגון", "שאבדה", "לה", "דרך", "באותה", "חצר", "והאמר", "רבי", "חנינא", "עד", "מקום", "מחיצה", "מחלוקת"]
def paragraph14 : List String := ["אימא", "על", "מקום", "מחיצה", "מחלוקת"]
def paragraph15 : List String := ["ואיבעית", "אימא", "בצידי", "רשות", "הרבים", "קמיפלגי", "דרבי", "אליעזר", "סבר", "צידי", "רשות", "הרבים", "כרשות", "הרבים", "דמו", "ורבנן", "סברי", "צידי", "רשות", "הרבים", "לאו", "כרשות", "הרבים", "דמו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev disputeCovers (wholeCourtyard : Bool) (reading : Nat) : Bool := if reading = 0 then wholeCourtyard else !wholeCourtyard
abbrev publicDomain (eliezerView beside : Bool) : Bool := eliezerView && beside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 11).take 2 = ["רבי", "חנינא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 5 = ["אימא", "על", "מקום", "מחיצה", "מחלוקת"]) ∧
    (disputeCovers true 0 = true ∧ disputeCovers true 1 = false ∧ disputeCovers false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 31).take 6 = ["צידי", "רשות", "הרבים", "כרשות", "הרבים", "דמו"]) ∧
    (publicDomain true true = true ∧ publicDomain false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RabbiHaninaOnThePartitionsPlace
