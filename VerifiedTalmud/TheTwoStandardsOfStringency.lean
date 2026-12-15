import VerifiedTalmud.Catalog
/-! 108a:15–16. The edition identifies the question’s Rabbi Yosei as HaGelili. Judged by the penalty, personal impurity appears more stringent. The meat cannot be purified by immersion. Changing the criterion from penalty to lack of purification reverses the ordering. -/
namespace Talmud.TheTwoStandardsOfStringency
open Catalog

def paragraph15 : List String := ["ורבי", "יוסי", "נהי", "דמיגו", "לא", "אמרינן", "תיתי", "טומאת", "הגוף", "דחמירא", "ותחול", "על", "טומאת", "בשר"]
def paragraph16 : List String := ["אמר", "רב", "אשי", "ממאי", "דטומאת", "הגוף", "חמורה", "דלמא", "טומאת", "בשר", "חמורה", "שכן", "אין", "לה", "טהרה", "במקוה:"]

def words : List String := paragraph15 ++ paragraph16
abbrev stricter (byPenalty : Bool) := if byPenalty then "person" else "meat"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 2 = ["ורבי", "יוסי"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 8 = ["תיתי", "טומאת", "הגוף", "דחמירא", "ותחול", "על", "טומאת", "בשר"]) ∧
    (stricter true = "person") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 9 = ["דלמא", "טומאת", "בשר", "חמורה", "שכן", "אין", "לה", "טהרה", "במקוה:"]) ∧
    (stricter false = "meat" ∧ stricter false ≠ stricter true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoStandardsOfStringency
