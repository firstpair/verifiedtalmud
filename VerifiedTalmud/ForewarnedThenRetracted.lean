import VerifiedTalmud.Catalog
/-! 37a:14–16. An ox forewarned for people is not thereby forewarned for animals. Flags: it was forewarned for animals; it retracted. As a case of retraction: forewarned for both, it then stood by animals three times without goring, so it is no longer forewarned for them. -/
namespace Talmud.ForewarnedThenRetracted
open Catalog

def paragraph14 : List String := ["רב", "פפא", "דייק", "מרישא", "דקתני", "מועד", "לאדם", "אינו", "מועד", "לבהמה", "אי", "אמרת", "בשלמא", "אינו", "מועד", "תנן", "סתמא", "לא", "הוי", "מועד", "הא", "קמ\"ל", "דאפילו", "מאדם", "לבהמה", "נמי", "סתמא", "לא", "הוי", "מועד"]
def paragraph15 : List String := ["אלא", "אי", "אמרת", "ואינו", "מועד", "קתני", "הא", "סתמא", "הוי", "מועד", "השתא", "י\"ל", "מבהמה", "לבהמה", "סתמא", "הוי", "מועד", "מאדם", "לבהמה", "צריכא", "למימר", "דהוי", "מועד"]
def paragraph16 : List String := ["ורב", "זביד", "אמר", "לך", "רישא", "אחזרה", "קאי", "כגון", "דהוה", "מועד", "לאדם", "ומועד", "לבהמה", "והדר", "ביה", "מבהמה", "דקאי", "גבי", "בהמה", "תלתא", "זימני", "ולא", "נגח", "מהו", "דתימא", "כיון", "דלא", "הדר", "ביה", "מאדם", "חזרה", "דבהמה", "לאו", "חזרה", "היא", "קמ\"ל", "דחזרה", "דבהמה", "מיהא", "חזרה", "היא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev forewarnedForAnimals (wasForAnimals retracted : Bool) := wasForAnimals && !retracted

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "דייק"]) else
  if p = «rav-zevid» then decide ((words.drop 53).take 2 = ["ורב", "זביד"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 0).take 10 = ["רב", "פפא", "דייק", "מרישא", "דקתני", "מועד", "לאדם", "אינו", "מועד", "לבהמה"]) ∧
    (forewarnedForAnimals false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 53).take 7 = ["ורב", "זביד", "אמר", "לך", "רישא", "אחזרה", "קאי"]) ∧
    (forewarnedForAnimals true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ForewarnedThenRetracted
