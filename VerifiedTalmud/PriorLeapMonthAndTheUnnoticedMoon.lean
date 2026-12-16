import VerifiedTalmud.Catalog
/-! 9a:5–6. The preceding full intercalary month cancels one short month in the reckoning. Relative to six short months the adjusted count leaves a single day, attributed to observers missing the sighting. -/
namespace Talmud.PriorLeapMonthAndTheUnnoticedMoon
open Catalog

def paragraph5 : List String := ["כדאמר", "רב", "משרשיא", "כגון", "שהיתה", "שנה", "מעוברת", "הכא", "נמי", "כגון", "שהיתה", "שנה", "שלפניה", "מעוברת", "דל", "ירחא", "חסירא", "בהדי", "ירחא", "מליא"]
def paragraph6 : List String := ["ואכתי", "איכא", "חד", "יומא", "סברי", "איתחזויי", "איתחזי", "ואנן", "לאו", "אדעתין"]

def words : List String := paragraph5 ++ paragraph6
abbrev advance130 (short full : Nat) := short - full

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 1).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 0).take 3 = ["כדאמר", "רב", "משרשיא"] ∧
     (words.drop 14).take 6 = ["דל", "ירחא", "חסירא", "בהדי", "ירחא", "מליא"]) ∧
    (8 - 1 = 7 ∧ advance130 8 6 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 20).take 4 = ["ואכתי", "איכא", "חד", "יומא"] ∧
     (words.drop 25).take 5 = ["איתחזויי", "איתחזי", "ואנן", "לאו", "אדעתין"]) ∧
    (advance130 (8 - 1) 6 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriorLeapMonthAndTheUnnoticedMoon
