import VerifiedTalmud.Catalog
/-! 11a:2. The list follows the verse’s images, with fire assigned to Nebuchadnezzar and water to Pharaoh. It does not order the rulers chronologically. Haman’s era supplies the third association. All three names are distinct. -/
namespace Talmud.FireWaterAndReliefInThePsalm
open Catalog

def words : List String := ["רבי", "חנינא", "בר", "פפא", "פתח", "לה", "פתחא", "להא", "פרשתא", "מהכא", "(תהלים", "סו,", "יב)", "הרכבת", "אנוש", "לראשנו", "באנו", "באש", "ובמים", "באש", "בימי", "נבוכדנצר", "הרשע", "ובמים", "בימי", "פרעה", "ותוציאנו", "לרויה", "בימי", "המן"]

abbrev eras := [«nebuchadnezzar»,«pharaoh»,«haman»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 0).take 4 = ["רבי", "חנינא", "בר", "פפא"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 21).take 1 = ["נבוכדנצר"]) else
  if p = «pharaoh» then decide ((words.drop 25).take 1 = ["פרעה"]) else
  if p = «haman» then decide ((words.drop 29).take 1 = ["המן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «haman» = true ∧
     (words.drop 19).take 7 = ["באש", "בימי", "נבוכדנצר", "הרשע", "ובמים", "בימי", "פרעה"]) ∧
    (eras.take 2 = [«nebuchadnezzar»,«pharaoh»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «haman» = true ∧
     (words.drop 26).take 4 = ["ותוציאנו", "לרויה", "בימי", "המן"]) ∧
    (eras.drop 2 = [«haman»] ∧ eras.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FireWaterAndReliefInThePsalm
