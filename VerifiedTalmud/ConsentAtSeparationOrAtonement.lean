import VerifiedTalmud.Catalog
/-! 21b:6–7. The flags mark consent at the time of separating the animal and Shmuel’s reading, which places the required consent there; Ulla places it at atonement. Each baraita speaks of a different time. The flags mark Shmuel’s reading and its reversal. Shmuel puts the first baraita at atonement; Ulla reads them the other way round. -/
namespace Talmud.ConsentAtSeparationOrAtonement
open Catalog

def paragraph6 : List String := ["שמואל", "מוקי", "לה", "בשעת", "הפרשה", "עולא", "מוקי", "לה", "בשעת", "כפרה", "אמר", "רב", "פפא", "מתנייתא", "אהדדי", "לא", "קשיין", "הא", "בשעת", "כפרה", "הא", "בשעת", "הפרשה"]
def paragraph7 : List String := ["ואמוראי", "נמי", "לא", "קשיא", "שמואל", "מוקי", "קמייתא", "בשעת", "כפרה", "בתרייתא", "בשעת", "הפרשה", "עולא", "מוקי", "איפכא", "אמוראי", "ודאי", "פליגי", "פשיטא"]

def words : List String := paragraph6 ++ paragraph7
abbrev requires (atSeparation shmuelReading : Bool) := atSeparation == shmuelReading
abbrev firstAtAtonement (shmuelReading reversed : Bool) := shmuelReading != reversed

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  if p = «ulla» then decide ((words.drop 5).take 1 = ["עולא"]) else
  if p = «rav-pappa» then decide ((words.drop 11).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 17).take 6 = ["הא", "בשעת", "כפרה", "הא", "בשעת", "הפרשה"]) ∧
    (requires x x = true ∧ requires true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 35).take 3 = ["עולא", "מוקי", "איפכא"]) ∧
    (firstAtAtonement true false = true ∧ firstAtAtonement false true = true ∧ firstAtAtonement x x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ConsentAtSeparationOrAtonement
