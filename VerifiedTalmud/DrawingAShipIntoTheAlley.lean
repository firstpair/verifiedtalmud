import VerifiedTalmud.Catalog
/-! 76b:3–4. The flags mark the public domain and handing over. Both say handing over the ship acquires it there, so drawing is not needed in the public domain. The flags mark drawing it from the public domain into an alley, the alley belonging to the owner, and renting its place. Drawing it into an alley acquires unless the alley is the owner’s and its place was not rented. -/
namespace Talmud.DrawingAShipIntoTheAlley
open Catalog

def paragraph3 : List String := ["במאי", "אוקימתא", "להא", "בתרייתא", "ברשות", "הרבים", "אימא", "סיפא", "וחכמים", "אומרים", "לא", "קנה", "עד", "שימשכנה", "ואי", "ברשות", "הרבים", "ממאן", "אוגיר", "ותו", "משיכה", "ברשות", "הרבים", "מי", "קניא", "והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מסירה", "קונה", "ברשות", "הרבים", "ובחצר", "שאינה", "של", "שניהם", "משיכה", "קונה", "בסימטא", "ובחצר", "שהיא", "של", "שניהם", "והגבהה", "קונה", "בכל", "מקום"]
def paragraph4 : List String := ["מאי", "עד", "שימשכנה", "נמי", "דקאמר", "ומאי", "עד", "שישכור", "את", "מקומה", "דקאמר", "הכי", "קאמר", "עד", "שימשכנה", "מרה\"ר", "לסימטא", "ואם", "רשות", "בעלים", "היא", "לא", "קנה", "עד", "שישכור", "את", "מקומה"]

def words : List String := paragraph3 ++ paragraph4
abbrev acquiredByDrawing (fromPublicToAlley ownersDomain rented : Bool) := fromPublicToAlley && (!ownersDomain || rented)
abbrev handoverAcquires (publicDomain handedOver : Bool) := publicDomain && handedOver

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 2 = ["אביי", "ורבא"]) else
  if p = «rava» then decide ((words.drop 27).take 2 = ["ורבא", "דאמרי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 3 = ["מסירה", "קונה", "ברשות"]) ∧
    (handoverAcquires true true = true ∧ handoverAcquires false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 66).take 6 = ["ואם", "רשות", "בעלים", "היא", "לא", "קנה"]) ∧
    (acquiredByDrawing true false r = true ∧ acquiredByDrawing true true false = false ∧ acquiredByDrawing true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DrawingAShipIntoTheAlley
