import VerifiedTalmud.Catalog
/-! 83a:1–2. True marks disqualification by reentry. Treating the altar and Curtain as one area removes this ground. The competing reading treats movement to the altar as exit. Both verdicts remain in the list because the dilemma stands. -/
namespace Talmud.ReturningTowardTheCurtain
open Catalog

def paragraph1 : List String := ["והוציאו", "למזבח", "והכניסן", "מהו"]
def paragraph2 : List String := ["הכא", "ודאי", "חד", "מקום", "הוא", "או", "[דילמא]", "יציאה", "קרינא", "ביה", "תיקו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev possibilities (countsAsExit : Bool) := if countsAsExit then [true] else [false]
abbrev readings := possibilities false ++ possibilities true

theorem textualCase  :
    ((words.drop 4).take 5 = ["הכא", "ודאי", "חד", "מקום", "הוא"]) ∧
    (possibilities false = [false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["יציאה", "קרינא", "ביה", "תיקו:"]) ∧
    (true ∈ readings ∧ false ∈ readings) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturningTowardTheCurtain
