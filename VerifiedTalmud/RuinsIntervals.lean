import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RuinsIntervals
open Catalog

/- SOURCE: Eruvin 21a:11–12.
MODELING: Test two consecutive gaps between the ruins shown to Rav Hisda. Measure in thirds of a cubit, taking seventy and two thirds as inclusive. Do not introduce huts as qualifying sites. -/

def chain (firstGap : Nat) (secondGap : Nat) := firstGap≤212 ∧ secondGap≤212

def singleGap (firstGap : Nat) (secondGap : Nat) := firstGap+secondGap≤212

def attribution11 : List String := ["א\"ל", "רב", "חסדא", "למרי", "בריה", "דרב", "הונא", "בריה", "דרב", "ירמיה", "בר", "אבא", "אמרי", "אתיתו", "מברנש", "לבי", "כנישתא", "דדניאל", "דהוה", "תלתא", "פרסי", "בשבתא", "אמאי", "סמכיתו", "אבורגנין", "הא", "אמר", "אבוה", "דאבוה", "משמיה", "דרב", "אין", "בורגנין", "בבבל"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution11.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «mari-son-of-huna-eruvin» then decide ((attribution11.drop 3).take 9 = ["למרי", "בריה", "דרב", "הונא", "בריה", "דרב", "ירמיה", "בר", "אבא"]) else
  if p = «daniel» then decide ((attribution11.drop 17).take 1 = ["דדניאל"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((attribution11.drop 27).take 2 = ["אבוה", "דאבוה"]) else
  if p = «rav» then decide ((attribution11.drop 29).take 2 = ["משמיה", "דרב"]) else
  false

theorem combinedLimit (firstGap : Nat) (secondGap : Nat) : (participant «rav-chisda» = true ∧
     participant «mari-son-of-huna-eruvin» = true ∧
     participant «daniel» = true ∧
     participant «rav-yirmeyah-b-abba» = true ∧
     participant «rav» = true) ∧
    (chain firstGap secondGap → firstGap+secondGap≤424 ∧ (firstGap+secondGap=424 ↔ firstGap=212 ∧ secondGap=212)) := by
  refine ⟨by decide, ?_⟩
  unfold chain at *
  grind

theorem intermediateSiteMatters (firstGap : Nat) (secondGap : Nat) : (participant «rav-chisda» = true ∧
     participant «mari-son-of-huna-eruvin» = true ∧
     participant «daniel» = true ∧
     participant «rav-yirmeyah-b-abba» = true ∧
     participant «rav» = true) ∧
    (firstGap≤212 → (chain firstGap secondGap ∧ ¬singleGap firstGap secondGap ↔ 212-firstGap<secondGap ∧ secondGap≤212)) := by
  refine ⟨by decide, ?_⟩
  unfold chain singleGap at *
  grind

end Talmud.RuinsIntervals
