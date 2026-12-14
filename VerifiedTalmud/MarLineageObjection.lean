import VerifiedTalmud.Catalog
/-! 88a:14–16. Abstract only the distinction drawn in the reply to the objection about Mar son of Ravina’s reading. Up and down represent legally recognized lineage in each direction. Compare two people with the same upward status. The test concerns this lineage distinction alone, not general eligibility as a witness. -/
namespace Talmud.MarLineageObjection
open Catalog

def paragraph14 : List String := ["מר", "בריה", "דרבינא", "אמר", "אמר", "קרא", "(דברים", "כד,", "טז)", "לא", "יומתו", "אבות", "על", "בנים", "לא", "יומתו", "על", "פי", "אבות", "שאין", "להם", "חייס", "בנים", "דאי", "ס\"ד", "כדאמרינן", "לא", "יומתו", "אבות", "על", "בנים", "בעדות", "בנים", "לכתוב", "רחמנא", "לא", "יומתו", "אבות", "על", "בניהם", "מאי", "בנים", "ש\"מ", "דלא", "יומתו", "ע\"פ", "אבות", "שאין", "להם", "חייס", "בנים"]
def paragraph15 : List String := ["אלא", "מעתה", "ובנים", "לא", "יומתו", "על", "אבות", "ה\"נ", "לא", "יומתו", "ע\"פ", "בנים", "שאין", "להם", "חייס", "אבות", "אלא", "גר", "ה\"נ", "דפסול", "לעדות"]
def paragraph16 : List String := ["אמרי", "הכי", "השתא", "גר", "נהי", "דאין", "לו", "חייס", "למעלה", "למטה", "יש", "לו", "חייס", "לאפוקי", "עבד", "דאין", "לו", "חייס", "לא", "למעלה", "ולא", "למטה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev noLinks (up down : Bool) := !up && !down

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 0).take 1 = ["מר"]) else
  false

theorem textualCase (up down : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 0).take 4 = ["מר", "בריה", "דרבינא", "אמר"] ∧
     (words.drop 75).take 10 = ["גר", "נהי", "דאין", "לו", "חייס", "למעלה", "למטה", "יש", "לו", "חייס"]) ∧
    ((!up) ≠ noLinks up down ↔ up = false ∧ down = true) := by
  refine ⟨by decide, ?_⟩
  cases up <;> cases down <;> decide

theorem consequence (up a b : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 87).take 7 = ["דאין", "לו", "חייס", "לא", "למעלה", "ולא", "למטה"]) ∧
    (noLinks up a ≠ noLinks up b ↔ up = false ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases up <;> cases a <;> cases b <;> decide

end Talmud.MarLineageObjection
