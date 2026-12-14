import VerifiedTalmud.Catalog
/-! 15a:10. Years are counted back from the destruction of the Temple. Hillel, Shimon, Gamliel and Shimon held the presidency for the last hundred years, so the earliest of them began a hundred years before it, outside the eighty years, while their successors fall within it. Hillel’s son Shimon has no catalog entry; Gamliel and Shimon are taken to be Rabban Gamliel the Elder and his son Rabban Shimon ben Gamliel. They lived long before Hillel, more than a hundred years before the destruction, so any decree of theirs falls outside the last eighty years. -/
namespace Talmud.PresidentsOfTheLastHundredYears
open Catalog

def words : List String := ["וכי", "תימא", "בפ'", "שנה", "נמי", "אינהו", "הוו", "והתניא", "הלל", "ושמעון", "גמליאל", "ושמעון", "נהגו", "נשיאותן", "(לפני)", "הבית", "מאה", "שנה", "ואילו", "יוסי", "בן", "יועזר", "איש", "צרידה", "ויוסי", "בן", "יוחנן", "הוו", "קדמי", "טובא"]

abbrev withinEighty (yearsBeforeDestruction : Nat) : Bool := decide (yearsBeforeDestruction ≤ 80)

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 8).take 2 = ["הלל", "ושמעון"]) else
  if p = «rabban-gamliel-hazaken-(i)» then decide ((words.drop 10).take 3 = ["גמליאל", "ושמעון", "נהגו"]) else
  if p = «rabban-shimon-b-gamliel» then decide ((words.drop 10).take 3 = ["גמליאל", "ושמעון", "נהגו"]) else
  if p = «yose-b-yoezer» then decide ((words.drop 19).take 3 = ["יוסי", "בן", "יועזר"]) else
  if p = «yose-b-yochanan» then decide ((words.drop 24).take 3 = ["ויוסי", "בן", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «hillel» = true ∧
     inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     inPassage «rabban-shimon-b-gamliel» = true ∧
     inPassage «yose-b-yoezer» = true ∧
     inPassage «yose-b-yochanan» = true ∧
     (words.drop 15).take 3 = ["הבית", "מאה", "שנה"]) ∧
    (withinEighty 100 = false ∧ withinEighty 80 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «hillel» = true ∧
     inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     inPassage «rabban-shimon-b-gamliel» = true ∧
     inPassage «yose-b-yoezer» = true ∧
     inPassage «yose-b-yochanan» = true ∧
     (words.drop 18).take 12 = ["ואילו", "יוסי", "בן", "יועזר", "איש", "צרידה", "ויוסי", "בן", "יוחנן", "הוו", "קדמי", "טובא"]) ∧
    (n > 100 → withinEighty n = false) := by
  refine ⟨by decide, ?_⟩
  intro hn
  simp [withinEighty]
  omega

end Talmud.PresidentsOfTheLastHundredYears
