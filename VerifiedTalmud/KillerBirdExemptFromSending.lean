import VerifiedTalmud.Catalog
/-! 138b:10–11. The flags mark that the bird is consecrated and that it killed a person. A consecrated bird must be brought to the Temple treasurer, so the command to send it away does not apply; the mitzva applies only when neither holds. The same flags. Ravina applies the same exclusion: a kosher bird that killed a person must be brought to court, so one is exempt from sending it away whatever its status. Plain Ravina is entered as ravina-(i) by the project convention. -/
namespace Talmud.KillerBirdExemptFromSending
open Catalog

def paragraph10 : List String := ["בחולין", "אבל", "לא", "במוקדשים:", "אמאי", "לא", "דאמר", "קרא", "(דברים", "כב,", "ז)", "שלח", "תשלח", "את", "האם", "במי", "שאתה", "מצווה", "לשלחו", "יצא", "זה", "שאי", "אתה", "מצווה", "לשלחו", "אלא", "להביאו", "לידי", "גזבר"]
def paragraph11 : List String := ["אמר", "רבינא", "הלכך", "עוף", "טהור", "שהרג", "את", "הנפש", "פטור", "משלוח", "מ\"ט", "דאמר", "קרא", "שלח", "תשלח", "את", "האם", "במי", "שאתה", "מצווה", "לשלחו", "יצא", "זה", "שאי", "אתה", "מצווה", "לשלחו", "אלא", "להביאו", "לב\"ד", "היכי", "דמי", "אי", "דגמר", "דיניה"]

def words : List String := paragraph10 ++ paragraph11
abbrev mustSend (sacred killedPerson : Bool) : Bool := !sacred && !killedPerson

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 29).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (s k : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 19).take 10 = ["יצא", "זה", "שאי", "אתה", "מצווה", "לשלחו", "אלא", "להביאו", "לידי", "גזבר"]) ∧
    (mustSend s k = true ↔ s = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

theorem consequence (s k : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 32).take 7 = ["עוף", "טהור", "שהרג", "את", "הנפש", "פטור", "משלוח"]) ∧
    (k = true → mustSend s k = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

end Talmud.KillerBirdExemptFromSending
