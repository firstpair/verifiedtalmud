import VerifiedTalmud.Catalog
/-! 103a:1–2. View 1 is Rav’s, for whom it resembles making a hole for building; view 2 is Shmuel’s, who needs a completed labor, so the case is one where the iron spike is left in the hole. It adds one who hollows out a smaller measure in a block fit for a kav. The sizes, three quarters of a kav against a whole one, are supplied in quarter-kav units. -/
namespace Talmud.DrillingAndTheHollowedMeasure
open Catalog

def paragraph1 : List String := ["הקודח", "כל", "שהוא", "חייב", "בשלמא", "לרב", "מיחזי", "כמאן", "דחר", "חורתא", "לבניינא", "אלא", "לשמואל", "לאו", "גמר", "מלאכה", "הוא", "הכא", "במאי", "עסקינן", "דבזעיה", "ברמצא", "דפרזלא", "ושבקיה", "בגוויה", "דהיינו", "גמר", "מלאכה:"]
def paragraph2 : List String := ["זה", "הכלל:", "זה", "הכלל", "לאתויי", "מאי", "לאתויי", "דחק", "קפיזא", "בקבא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (view : Nat) (finished : Bool) := view == 1 || finished

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["לשמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 7 = ["דבזעיה", "ברמצא", "דפרזלא", "ושבקיה", "בגוויה", "דהיינו", "גמר"]) ∧
    (liable 1 f = true ∧ (liable 2 f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (kav kefiza : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 3 = ["לאתויי", "דחק", "קפיזא"]) ∧
    (kav = 4 → kefiza = 3 → kefiza < kav) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DrillingAndTheHollowedMeasure
