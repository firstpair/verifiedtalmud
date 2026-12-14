import VerifiedTalmud.Catalog
/-! 17a:6–7. The second flag records that the handful is what permits the item the intent concerns. It permits the remainder, not the frankincense. Rav Ḥisda reports in Rav’s name that burning with intent for a later burning does not make piggul. -/
namespace Talmud.HandfulAndFrankincense
open Catalog

def paragraph6 : List String := ["ה\"מ", "היכא", "דחישב", "בהו", "בשירים", "דקומץ", "מתיר", "דידהו", "אבל", "הכא", "דקומץ", "לאו", "מתיר", "דלבונה", "הוא", "לא", "מצי", "מפגל", "ביה"]
def paragraph7 : List String := ["א\"ל", "אביי", "עני", "מרי", "משמיה", "דרב", "א\"ל", "אין", "איתמר", "נמי", "אמר", "רב", "חסדא", "אמר", "רב", "אין", "הקטרה", "מפגלת", "הקטרה"]

def words : List String := paragraph6 ++ paragraph7
abbrev piggul (improperIntent handfulPermitsIt : Bool) := improperIntent && handfulPermitsIt
def tradent (first : Bool) : Person := if first then «rav-chisda» else «rav»
abbrev burningPiggul (intentForLaterBurning ruleOfRav : Bool) := intentForLaterBurning && !ruleOfRav

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 2 = ["אביי", "עני"]) else
  if p = «rav-chisda» then decide ((words.drop 30).take 2 = ["רב", "חסדא"]) else
  if p = «rav» then decide ((words.drop 23).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 8 = ["דקומץ", "לאו", "מתיר", "דלבונה", "הוא", "לא", "מצי", "מפגל"]) ∧
    (piggul true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 34).take 4 = ["אין", "הקטרה", "מפגלת", "הקטרה"]) ∧
    (tradent true = «rav-chisda» ∧ tradent false = «rav» ∧ burningPiggul true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulAndFrankincense
