import VerifiedTalmud.Catalog
/-! 15a:9. Record the names in grammatical order in Rav’s interpretation of what Mordekhai knew. Shmuel uses royal titles. Test for explicit names without assigning identities to the titles. -/
namespace Talmud.MordekhaiTwoReadings
open Catalog

def words : List String := ["ומרדכי", "ידע", "את", "כל", "אשר", "נעשה", "מאי", "אמר", "רב", "אמר", "גבה", "המן", "מאחשורוש", "ושמואל", "אמר", "גבר", "מלכא", "עילאה", "ממלכא", "תתאה"]

abbrev namedComparison (p : Person) : Option (Person × Person) := if p = «rav» then some («haman»,«ahasuerus») else none

def inPassage (p : Person) : Bool :=
  if p = «mordekhai» then decide ((words.drop 0).take 1 = ["ומרדכי"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["רב"]) else
  if p = «haman» then decide ((words.drop 11).take 1 = ["המן"]) else
  if p = «ahasuerus» then decide ((words.drop 12).take 1 = ["מאחשורוש"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «mordekhai» = true ∧
     inPassage «rav» = true ∧
     inPassage «haman» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 5 = ["רב", "אמר", "גבה", "המן", "מאחשורוש"]) ∧
    (namedComparison «rav» = some («haman»,«ahasuerus»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mordekhai» = true ∧
     inPassage «rav» = true ∧
     inPassage «haman» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 7 = ["ושמואל", "אמר", "גבר", "מלכא", "עילאה", "ממלכא", "תתאה"]) ∧
    (¬ ∃ x, namedComparison «rav» = some x ∧ namedComparison «shmuel-(amora)» = some x) := by
  refine ⟨by decide, ?_⟩
  intro h
  obtain ⟨x, _, hx⟩ := h
  have hnone : namedComparison «shmuel-(amora)» = none := by decide
  rw [hnone] at hx
  contradiction

end Talmud.MordekhaiTwoReadings
