import VerifiedTalmud.Catalog
/-! 29b:4–5. The second flag means the practice was already common in Neharde’a, as Rav Naḥman says it was. The first flag means she saw it done in her father’s house, and the second that her father, Rami bar Ḥama, was meticulous in practice. -/
namespace Talmud.SievesOfNehardea
open Catalog

def paragraph4 : List String := ["דרש", "רבא", "בר", "רב", "הונא", "זוטי", "אפתחא", "דנהרדעא", "שונין", "קמח", "ביום", "טוב", "אמר", "להו", "רב", "נחמן", "פוקו", "ואמרו", "ליה", "לאבא", "שקילא", "טיבותך", "ושדי", "אחזרי", "פוק", "חזי", "כמה", "מהולתא", "הדרן", "בנהרדעא"]
def paragraph5 : List String := ["דביתהו", "דרב", "יוסף", "נהלא", "קמחא", "אגבא", "דמהולתא", "אמר", "לה", "חזי", "דאנא", "רפתא", "מעליתא", "בעינא", "דביתהו", "דרב", "אשי", "נהלא", "קמחא", "אגבא", "דפתורא", "אמר", "רב", "אשי", "הא", "דידן", "ברתיה", "דרמי", "בר", "חמא", "ורמי", "בר", "חמא", "מרא", "דעובדא", "הוה", "ואי", "לאו", "דחזיא", "מבי", "נשא", "לא", "הוה", "עבדא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev teachesNew (permitted alreadyDone : Bool) := permitted && !alreadyDone
abbrev wouldDo (sawAtHome fatherMeticulous : Bool) := sawAtHome && fatherMeticulous

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 1 = ["נחמן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 1 = ["יוסף"]) else
  if p = «rav-ashi» then decide ((words.drop 46).take 1 = ["אשי"]) else
  if p = «rami-b-hama» then decide ((words.drop 60).take 3 = ["ורמי", "בר", "חמא"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 26).take 4 = ["כמה", "מהולתא", "הדרן", "בנהרדעא"]) ∧
    (teachesNew p a = true ↔ p = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 66).take 7 = ["ואי", "לאו", "דחזיא", "מבי", "נשא", "לא", "הוה"]) ∧
    (wouldDo s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.SievesOfNehardea
