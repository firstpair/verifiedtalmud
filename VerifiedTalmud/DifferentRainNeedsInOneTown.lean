import VerifiedTalmud.Catalog
/-! 18b:15. Track adequate rain for crops, trees and water storage separately. The premise leaves complete drought to the separate rule. Read the two towns in Amos from the perspective of the dry one. The comparison is directional. -/
namespace Talmud.DifferentRainNeedsInOneTown
open Catalog

def words : List String := ["ירדו", "לצמחין", "אבל", "לא", "ירדו", "לאילן", "לאילן", "ולא", "לצמחין", "לזה", "ולזה", "אבל", "לא", "לבורות", "לשיחין", "ולמערות", "מתריעין", "עליהן", "מיד", "וכן", "עיר", "שלא", "ירדו", "עליה", "גשמים", "דכתיב", "(עמוס", "ד,", "ז)", "והמטרתי", "על", "עיר", "אחת", "ועל", "עיר", "אחת", "לא", "אמטיר", "חלקה", "אחת", "תמטר", "וגו'"]

abbrev alarm (plants trees stores : Bool) := (!plants && trees) || (plants && !trees) || (plants && trees && !stores)
abbrev uneven (here there : Bool) := !here && there

def inPassage (p : Person) : Bool :=
  if p = «amos» then decide ((words.drop 26).take 1 = ["(עמוס"]) else
  false

theorem textualCase (p t s : Bool) :
    (inPassage «amos» = true ∧
     (words.drop 0).take 9 = ["ירדו", "לצמחין", "אבל", "לא", "ירדו", "לאילן", "לאילן", "ולא", "לצמחין"] ∧
     (words.drop 9).take 10 = ["לזה", "ולזה", "אבל", "לא", "לבורות", "לשיחין", "ולמערות", "מתריעין", "עליהן", "מיד"]) ∧
    ((p || t) = true → (alarm p t s = false ↔ p = true ∧ t = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «amos» = true ∧
     (words.drop 19).take 6 = ["וכן", "עיר", "שלא", "ירדו", "עליה", "גשמים"] ∧
     (words.drop 26).take 12 = ["(עמוס", "ד,", "ז)", "והמטרתי", "על", "עיר", "אחת", "ועל", "עיר", "אחת", "לא", "אמטיר"]) ∧
    (uneven h true = true ↔ h = false ∧ uneven true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DifferentRainNeedsInOneTown
