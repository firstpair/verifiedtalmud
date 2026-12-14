import VerifiedTalmud.Catalog
/-! 68b:16–17. The flag records that it was brought back inside. The constant functions record that Rav affirms birth for limbs and Rabbi Yoḥanan denies it. -/
namespace Talmud.BirthOfLimbs
open Catalog

def paragraph16 : List String := ["דכתיב", "(דברים", "יב,", "יז)", "לא", "תוכל", "לאכול", "בשעריך", "מעשר", "דגנך", "וגו'", "בשעריך", "הוא", "דלא", "תיכול", "אבל", "יצאו", "חוץ", "למחיצתן", "וחזרו", "מותרין"]
def paragraph17 : List String := ["במערבא", "מתנו", "הכי", "רב", "אמר", "יש", "לידה", "לאברים", "ורבי", "יוחנן", "אמר", "אין", "לידה", "לאברים"]

def words : List String := paragraph16 ++ paragraph17
abbrev permittedAgain (returned : Bool) := returned
abbrev ravView (_x : Bool) := true
abbrev yohananView (_x : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 24).take 2 = ["רב", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["אבל", "יצאו", "חוץ", "למחיצתן", "וחזרו", "מותרין"]) ∧
    (permittedAgain r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 11 = ["רב", "אמר", "יש", "לידה", "לאברים", "ורבי", "יוחנן", "אמר", "אין", "לידה", "לאברים"]) ∧
    (∀ x : Bool, ravView x ≠ yohananView x) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirthOfLimbs
