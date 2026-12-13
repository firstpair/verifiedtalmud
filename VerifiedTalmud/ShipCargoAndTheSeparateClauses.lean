import VerifiedTalmud.Catalog
/-! 78b:4. Rav Pappa identifies the cargo as merchandise inside the ship. Assuming a shared location condition would force the second clause to concern items aboard as well. The reply treats the clauses separately. Fixing only the first location admits both values for the second. It does not force the second location to be different. -/
namespace Talmud.ShipCargoAndTheSeparateClauses
open Catalog

def words : List String := ["אדרבה", "אימא", "רישא", "אבל", "לא", "מכר", "לא", "את", "העבדים", "ולא", "את", "האנתיקי", "ואמרינן", "מאי", "אנתיקי", "אמר", "רב", "פפא", "עיסקא", "דבגוה", "ומדרישא", "בעודן", "עליו", "סיפא", "נמי", "בעודן", "עליו", "אלא", "תנא", "מילי", "מילי", "קתני"]

def tied (first second : Bool) := first == second

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 16).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 5 = ["אמר", "רב", "פפא", "עיסקא", "דבגוה"] ∧
     (words.drop 20).take 7 = ["ומדרישא", "בעודן", "עליו", "סיפא", "נמי", "בעודן", "עליו"]) ∧
    (tied true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 5 = ["אמר", "רב", "פפא", "עיסקא", "דבגוה"] ∧
     (words.drop 27).take 5 = ["אלא", "תנא", "מילי", "מילי", "קתני"]) ∧
    (([true,false].map (fun b => tied true b)) = [true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShipCargoAndTheSeparateClauses
