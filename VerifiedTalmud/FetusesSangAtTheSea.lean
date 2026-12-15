import VerifiedTalmud.Catalog
/-! 30b:16–17. Who 0 is a baby on its mother’s lap, 1 a nursing infant, 2 a fetus; the flag marks Rabbi Meir’s view. The baby raised its neck and the infant let go of the breast, and they said “This is my God”. Rabbi Meir derives that even fetuses in the womb sang; the model gives no view of Rabbi Yosei HaGelili on fetuses beyond his baraita. -/
namespace Talmud.FetusesSangAtTheSea
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "דרש", "רבי", "יוסי", "הגלילי", "בשעה", "שעלו", "ישראל", "מן", "הים", "נתנו", "עיניהם", "לומר", "שירה", "וכיצד", "אמרו", "שירה", "עולל", "מוטל", "על", "ברכי", "אמו", "ותינוק", "יונק", "משדי", "אמו", "כיון", "שראו", "את", "השכינה", "עולל", "הגביה", "צוארו", "ותינוק", "שמט", "דד", "מפיו", "ואמרו", "זה", "אלי", "ואנוהו", "שנאמר", "(תהלים", "ח,", "ג)", "מפי", "עוללים", "ויונקים", "יסדת", "עוז"]
def paragraph17 : List String := ["היה", "רבי", "מאיר", "אומר", "מנין", "שאפי'", "עוברים", "שבמעי", "אמן", "אמרו", "שירה", "שנאמר"]

def words : List String := paragraph16 ++ paragraph17
abbrev sang (who : Nat) (followsMeir : Bool) : Bool := decide (who < 2) || followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 4 = ["דרש", "רבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-meir» then decide ((words.drop 51).take 4 = ["היה", "רבי", "מאיר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 7 = ["עולל", "הגביה", "צוארו", "ותינוק", "שמט", "דד", "מפיו"]) ∧
    (sang 0 false = true ∧ sang 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 55).take 7 = ["מנין", "שאפי'", "עוברים", "שבמעי", "אמן", "אמרו", "שירה"]) ∧
    (sang 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FetusesSangAtTheSea
