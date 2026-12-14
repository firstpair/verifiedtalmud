import VerifiedTalmud.Catalog
/-! 3b:8–9. A valid sprinkling removes misuse from offerings of the most sacred order and brings it on those of lesser sanctity. A disqualified one does neither. The first flag marks loaves inside the wall. -/
namespace Talmud.DisqualifiedSprinklingAndMisuse
open Catalog

def paragraph8 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "זריקת", "פיגול", "אינו", "מוציא", "מידי", "מעילה", "בקדשי", "קדשים", "ואינו", "מביא", "לידי", "מעילה", "בקדשים", "קלים"]
def paragraph9 : List String := ["יתיב", "אביי", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "רב", "פפא", "לאביי", "השוחט", "את", "התודה", "לפנים", "ולחמה", "חוץ", "לחומה", "לא", "קדש", "את", "הלחם"]

def words : List String := paragraph8 ++ paragraph9
abbrev misuseApplies (mostHoly validSprinkling : Bool) := if mostHoly then !validSprinkling else validSprinkling
abbrev breadSanctified (loavesInside slaughtered : Bool) := loavesInside && slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "זריקת"]) else
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  if p = «rav-pappa» then decide ((words.drop 26).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 14 = ["זריקת", "פיגול", "אינו", "מוציא", "מידי", "מעילה", "בקדשי", "קדשים", "ואינו", "מביא", "לידי", "מעילה", "בקדשים", "קלים"]) ∧
    (misuseApplies true false = true ∧ misuseApplies false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 29).take 11 = ["השוחט", "את", "התודה", "לפנים", "ולחמה", "חוץ", "לחומה", "לא", "קדש", "את", "הלחם"]) ∧
    (breadSanctified i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DisqualifiedSprinklingAndMisuse
