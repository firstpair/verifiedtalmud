import VerifiedTalmud.Catalog
/-! 54b:4. In the exchange involving Rav Aḥa and Ravina, treating humans as a class keeps the human exclusion independent of individual alertness. In the daylight case hold other conditions fixed. The alert ox forces a separate criterion beyond species, developed by Rava in 54b:5. -/
namespace Talmud.PitCompetenceSpeciesObjection
open Catalog

def words : List String := ["אלא", "מאי", "בן", "דעת", "מין", "בן", "דעת", "א\"ל", "והתניא", "נפל", "לתוכו", "שור", "בן", "דעת", "פטור"]

def context54bp3 : List String := ["א\"ל", "רב", "אחא", "לרבינא", "והתניא", "נפל", "לתוכו", "בר", "דעת", "פטור", "מאי", "לאו", "שור", "בר", "דעת", "א\"ל", "לא", "אדם", "אלא", "מעתה", "אדם", "בן", "דעת", "הוא", "דפטור", "הא", "לאו", "בן", "דעת", "הוא", "דחייב", "שור", "ולא", "אדם", "כתיב"]
def context54bp5 : List String := ["אלא", "אמר", "רבא", "שור", "והוא", "חרש", "שור", "והוא", "שוטה", "שור", "והוא", "קטן", "דוקא", "אבל", "שור", "והוא", "פקח", "פטור", "מאי", "טעמא", "דבעי", "ליה", "עיוני", "ומיזל", "תניא", "נמי", "הכי", "נפל", "לתוכו", "שור", "חרש", "שוטה", "וקטן", "וסומא", "ומהלך", "בלילה", "חייב", "פקח", "ומהלך", "ביום", "פטור:"]
def excluded (human alert : Bool) := human || alert
def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((context54bp3.drop 1).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((context54bp3.drop 3).take 1 = ["לרבינא"]) else
  if p = «rava» then decide ((context54bp5.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (alert : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["אלא", "מאי", "בן", "דעת", "מין", "בן", "דעת"]) ∧
    (excluded true alert = true) := by
  refine ⟨by decide, ?_⟩
  cases alert <;> decide

theorem consequence (alert : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["והתניא", "נפל", "לתוכו", "שור", "בן", "דעת", "פטור"]) ∧
    (excluded false alert ≠ false ↔ alert = true) := by
  refine ⟨by decide, ?_⟩
  cases alert <;> decide

end Talmud.PitCompetenceSpeciesObjection
