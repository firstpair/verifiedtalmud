import VerifiedTalmud.Catalog
/-! 27b:4–6. The first flag selects Rabbi Yoḥanan’s view, the second says the first sister died. For Rav he may marry the survivor whichever died. He permits the first if the second died, but forbids the second if the first died, since she was not fit for levirate marriage when she fell to him. -/
namespace Talmud.WhichSisterDiedFirst
open Catalog

def paragraph4 : List String := ["אמר", "רב", "הונא", "אמר", "רב", "ב'", "אחיות", "יבמות", "שנפלו", "לפני", "יבם", "אחד", "חלץ", "לראשונה", "הותרה", "חלץ", "לשנייה", "הותרה"]
def paragraph5 : List String := ["מתה", "ראשונה", "מותר", "בשנייה", "ואין", "צריך", "לומר", "מתה", "שנייה", "שמותר", "בראשונה", "משום", "דהויא", "יבמה", "שהותרה", "ונאסרה", "וחזרה", "והותרה", "תחזור", "להיתירה", "הראשון"]
def paragraph6 : List String := ["ורבי", "יוחנן", "אמר", "מתה", "שנייה", "מותר", "בראשונה", "אבל", "מתה", "ראשונה", "אסור", "בשנייה", "מ\"ט", "שכל", "יבמה", "שאין", "אני", "קורא", "בה", "בשעת", "נפילה", "יבמה", "יבא", "עליה", "הרי", "זו", "כאשת", "אח", "שיש", "לה", "בנים", "ואסורה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev permittedAfterDeath (yochananView firstDied : Bool) := !(yochananView && firstDied)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["אמר", "רב", "הונא", "אמר"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "ב'"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 4 = ["ורבי", "יוחנן", "אמר", "מתה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 4 = ["מתה", "ראשונה", "מותר", "בשנייה"]) ∧
    (permittedAfterDeath false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 46).take 5 = ["אבל", "מתה", "ראשונה", "אסור", "בשנייה"]) ∧
    (permittedAfterDeath true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhichSisterDiedFirst
