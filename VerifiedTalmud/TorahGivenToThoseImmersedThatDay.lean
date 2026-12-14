import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 86b:1. The first flag marks immersion that day, the second that sunset has passed. Women who immersed on Friday after an emission were still tevul yom until sunset. Abaye bar Ravin, who speaks with Rav Ḥanina bar Avin, is left unnamed: the catalog has abaye-b-avin (אביי בר אבין), possibly the same man. Rav Ḥanina bar Avin is linked to rabbi-hanina-b-avin, the same name, who appears with Abaye bar Avin in Megillah 7b. Readings: 0 it was given to them (Abaye bar Ravin and Rav Ḥanina bar Avin), 1 it was fit to be given to them (Mareimar’s answer to Ravina), 2 none. -/
namespace Talmud.TorahGivenToThoseImmersedThatDay
open Catalog

def words : List String := ["והא", "טבולי", "יום", "נינהו", "אביי", "בר", "רבין", "ורב", "חנינא", "בר", "אבין", "דאמרי", "תרווייהו", "ניתנה", "תורה", "לטבול", "יום", "יתיב", "מרימר", "וקאמר", "לה", "להא", "שמעת'", "א\"ל", "רבינא", "למרימר", "ניתנה", "קאמרת", "או", "ראויה", "קאמרת", "אמר", "ליה", "ראויה", "קאמינא"]

abbrev tevulYom (immersed sunsetPassed : Bool) : Bool := immersed && !sunsetPassed
abbrev reading (p : Person) : Nat := if p = «mareimar» then 1 else if p = «rabbi-hanina-b-avin» then 0 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-avin» then decide ((words.drop 7).take 4 = ["ורב", "חנינא", "בר", "אבין"]) else
  if p = «mareimar» then decide ((words.drop 17).take 2 = ["יתיב", "מרימר"]) else
  if p = «ravina-(i)» then decide ((words.drop 24).take 2 = ["רבינא", "למרימר"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-hanina-b-avin» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 4 = ["והא", "טבולי", "יום", "נינהו"]) ∧
    (tevulYom i s = true ↔ (i = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-avin» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 26).take 9 = ["ניתנה", "קאמרת", "או", "ראויה", "קאמרת", "אמר", "ליה", "ראויה", "קאמינא"]) ∧
    (reading «rabbi-hanina-b-avin» = 0 ∧ reading «mareimar» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahGivenToThoseImmersedThatDay
