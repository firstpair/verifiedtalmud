import VerifiedTalmud.Catalog
/-! 46b:2–3. The flags mark the inner membrane pierced and the outer intact. The halakha is that it protects, following Rav Yosef. Rav Aḥa and Ravina, who dispute this, are not linked: the passage does not settle which bearers of those names they are. The flags mark bubbling and lukewarm water. Hot water contracts and cold hardens the lung, so it is tested in lukewarm water; if it bubbles it is treif. -/
namespace Talmud.PiercedLungMembranesInLukewarmWater
open Catalog

def paragraph2 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "לא", "מגין", "וחד", "אמר", "מגין", "והלכתא", "מגין", "כדרב", "יוסף", "דאמר", "רב", "יוסף", "האי", "ריאה", "דאוושא", "אי", "ידעינן", "היכא", "אוושא", "מותבינן", "עלה", "גדפא", "או", "רוקא", "או", "גילא", "אי", "מבצבצא", "טרפה", "ואי", "לא", "כשרה", "ואי", "לא", "ידעינן", "היכא", "אוושא", "מייתינן", "מתיכלתא", "דמיא", "פשורי", "ומותבינן", "לה", "בגוה"]
def paragraph3 : List String := ["בחמימי", "לא", "דכווצי", "בקרירי", "לא", "דמטרשי", "אלא", "מותבינן", "בפשורי", "ונפחינא", "לה", "אי", "מבצבצא", "טרפה", "ואי", "לא", "כשרה", "תתאה", "אינקיב", "עילאה", "לא", "אינקיב", "והאי", "דאוושא", "זיקא", "דביני", "ביני", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev kosherLung (innerPierced outerIntact : Bool) : Bool := !innerPierced || outerIntact
abbrev treif (bubbles lukewarm : Bool) : Bool := lukewarm && bubbles

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 14).take 2 = ["כדרב", "יוסף"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 4 = ["והלכתא", "מגין", "כדרב", "יוסף"]) ∧
    (kosherLung true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 57).take 5 = ["אלא", "מותבינן", "בפשורי", "ונפחינא", "לה"]) ∧
    (treif b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PiercedLungMembranesInLukewarmWater
