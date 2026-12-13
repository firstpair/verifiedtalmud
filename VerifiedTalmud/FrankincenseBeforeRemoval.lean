import VerifiedTalmud.Catalog
/-! 59b:14. Improper intention before the frankincense is gathered. The model covers the two meal offerings named here and this ground of liability alone. -/
namespace Talmud.FrankincenseBeforeRemoval
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "אמר", "רב", "נחמן", "בר", "יצחק", "תניא", "מנחת", "חוטא", "ומנחת", "קנאות", "שנתן", "עליה", "לבונה", "מלקט", "את", "הלבונה", "וכשרה", "ואם", "עד", "שלא", "ליקט", "לבונתה", "חישב", "עליה", "בין", "חוץ", "לזמנו", "בין", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]

def named (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 4).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false
def disqualified (time place : Bool) := time || place
def excision (_time _place : Bool) := false

theorem symmetry (t p : Bool) :
    named «rav-nahman-b-yitzhak» = true ∧
    (words.drop 9).take 4 = ["מנחת", "חוטא", "ומנחת", "קנאות"] ∧
    (words.drop 27).take 6 = ["בין", "חוץ", "לזמנו", "בין", "חוץ", "למקומו"] ∧
    (disqualified t p = disqualified p t) := by
  cases t <;> cases p <;> decide

theorem liability (t p : Bool) :
    named «rav-nahman-b-yitzhak» = true ∧
    (words.drop 20).take 5 = ["ואם", "עד", "שלא", "ליקט", "לבונתה"] ∧
    (words.drop 33).take 4 = ["פסול", "ואין", "בו", "כרת"] ∧
    (disqualified t p ≠ excision t p ↔ t = true ∨ p = true) := by
  cases t <;> cases p <;> decide

end Talmud.FrankincenseBeforeRemoval
