import VerifiedTalmud.Catalog
/-! 63b:12. Fix the burning of the Paschal fats. Rav Pappa includes the priest through the prohibition on leaving sacrificial parts overnight. Possession refers to leaven. Compare extending the leaven prohibition to the priest with leaving him outside its scope. -/
namespace Talmud.ThePriestAndTheLeavenProhibition
open Catalog

def words : List String := ["אמר", "רב", "פפא", "הילכך", "כהן", "המקטיר", "את", "החלב", "עובר", "בלא", "תעשה", "הואיל", "וישנו", "בכלל", "הלנת", "אמורין"]

abbrev violates (included possesses : Bool) := included && possesses

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 7 = ["כהן", "המקטיר", "את", "החלב", "עובר", "בלא", "תעשה"] ∧
     (words.drop 11).take 5 = ["הואיל", "וישנו", "בכלל", "הלנת", "אמורין"]) ∧
    (violates true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 5 = ["הואיל", "וישנו", "בכלל", "הלנת", "אמורין"]) ∧
    (violates true p ≠ violates false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePriestAndTheLeavenProhibition
