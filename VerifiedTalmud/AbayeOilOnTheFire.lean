import VerifiedTalmud.Catalog
/-! 91b:3. In Abaye’s comparison, if oil on the fire must come from one of the listed remainders or a voluntary gift, excluding the gift forces a remainder. If a voluntary gift can account for the oil, the observation ceases to distinguish the presence or absence of a remainder. The text leaves difficulties for both readings. -/
namespace Talmud.AbayeOilOnTheFire
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "אימא", "סיפא", "אם", "ראית", "שמן", "שניתן", "על", "גבי", "אישים", "אי", "אתה", "צריך", "לשאול", "מהו", "אלא", "מותר", "רקיקי", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "שאין", "מתנדבין", "שמן", "מכלל", "דלמ\"ד", "מתנדב", "כולן", "לאישים", "לאביי", "קשיא", "רישא", "לרבי", "זירא", "קשיא", "סיפא"]

def explained (remnant volunteer : Bool) := remnant || volunteer
def identified (remnant volunteer : Bool) := explained remnant volunteer && !volunteer

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-zera» then decide ((words.drop 37).take 1 = ["זירא"]) else
  false

theorem textualCase (r v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "אביי", "אימא", "סיפא"] ∧
     (words.drop 17).take 11 = ["אלא", "מותר", "רקיקי", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "שאין", "מתנדבין", "שמן"]) ∧
    (identified r v = true ↔ r = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 28).take 5 = ["מכלל", "דלמ\"ד", "מתנדב", "כולן", "לאישים"] ∧
     (words.drop 33).take 7 = ["לאביי", "קשיא", "רישא", "לרבי", "זירא", "קשיא", "סיפא"]) ∧
    (explained true v = explained false v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AbayeOilOnTheFire
