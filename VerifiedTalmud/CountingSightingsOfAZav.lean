import VerifiedTalmud.Catalog
/-! 35a:12–13. “Hazav” and “zovo” count two sightings; the next one, the third, is compared to a woman, and there the examination concerns the offering. “Et” adds a sighting, so the comparison moves to the fourth. -/
namespace Talmud.CountingSightingsOfAZav
open Catalog

def paragraph12 : List String := ["רבנן", "לא", "דרשי", "אתים", "הזב", "חדא", "זובו", "תרתי", "לזכר", "בשלישי", "אקשיה", "רחמנא", "לנקבה"]
def paragraph13 : List String := ["ורבי", "אליעזר", "דריש", "אתים", "הזב", "חדא", "את", "תרתי", "זובו", "תלת", "ברביעי", "אקשיה", "רחמנא", "לנקבה"]

def words : List String := paragraph12 ++ paragraph13
abbrev comparedToFemaleAt (countedWords : Nat) (expoundsEt : Bool) : Nat := countedWords + (if expoundsEt then 1 else 0) + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 4 = ["בשלישי", "אקשיה", "רחמנא", "לנקבה"]) ∧
    (n = 2 → comparedToFemaleAt n false = 3) := by
  refine ⟨by decide, ?_⟩
  intro h; subst h; decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 4 = ["ברביעי", "אקשיה", "רחמנא", "לנקבה"]) ∧
    (n = 2 → comparedToFemaleAt n true = 4) := by
  refine ⟨by decide, ?_⟩
  intro h; subst h; decide

end Talmud.CountingSightingsOfAZav
