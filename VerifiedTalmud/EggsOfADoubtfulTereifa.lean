import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 58a:8–10. The first flag marks that the hen laid again, the second that the eggs are of the first clutch. We keep them: if she lays again they are permitted, otherwise forbidden. Ravina does not hold with Rav Aḥa bar Ya’akov that a tereifa can lay. The mishna’s forbidden egg of a tereifa is of the first clutch: read “was completed” in prohibition, not “grew”. Eggs of a later clutch are not at issue. -/
namespace Talmud.EggsOfADoubtfulTereifa
open Catalog

def paragraph8 : List String := ["רב", "אחא", "סבר", "לה", "כרב", "אחא", "בר", "יעקב", "ומתני", "לה", "לדאמימר", "כדאמרן"]
def paragraph9 : List String := ["רבינא", "לא", "סבר", "לה", "כדרב", "אחא", "בר", "יעקב", "ומתני", "לה", "לדאמימר", "בהאי", "לישנא", "אמר", "אמימר", "הני", "ביעי", "דספק", "טרפה", "דשיחלא", "קמא", "משהינן", "להו", "אי", "הדרה", "וטענה", "שריין", "ואי", "לא", "אסירן"]
def paragraph10 : List String := ["איתיביה", "רב", "אשי", "לאמימר", "ומודים", "בביצת", "טרפה", "שאסורה", "מפני", "שגדלה", "באיסור", "אמר", "ליה", "התם", "בדשיחלא", "קמא", "אם", "כן", "גדלה", "גמרה", "מבעי", "ליה", "תני", "גמרה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev eggsPermitted (laysAgain firstClutch : Bool) := !firstClutch || laysAgain

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 4).take 4 = ["כרב", "אחא", "בר", "יעקב"]) else
  if p = «ravina-(i)» then decide ((words.drop 12).take 1 = ["רבינא"]) else
  if p = «amemar» then decide ((words.drop 45).take 1 = ["לאמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 43).take 2 = ["רב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((paragraph8.drop 0).take 3 = ["רב", "אחא", "סבר"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 35).take 7 = ["אי", "הדרה", "וטענה", "שריין", "ואי", "לא", "אסירן"]) ∧
    (eggsPermitted l true = l)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 64).take 2 = ["תני", "גמרה"]) ∧
    (eggsPermitted l false = true ∧ eggsPermitted false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.EggsOfADoubtfulTereifa
