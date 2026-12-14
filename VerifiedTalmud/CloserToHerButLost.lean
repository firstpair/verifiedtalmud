import VerifiedTalmud.Catalog
/-! 78b:8–9. Shmuel explains closer to her as near enough for her to bend and take it, and still tells Rav Yehuda not to act until the bill reaches her hand. The bill lay closer to her and was lost before reaching her hand. After the husband died she was required to perform halitza. -/
namespace Talmud.CloserToHerButLost
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "שמואל", "לרב", "יהודה", "שיננא", "כדי", "שתשוח", "ותטלנו", "ואת", "לא", "תעביד", "עובדא", "עד", "דמטי", "גיטא", "לידה"]
def paragraph9 : List String := ["אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הוה", "עובדא", "הכי", "ואצרכוה", "חליצה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev actedUpon (closerToHer reachedHand : Bool) := closerToHer && reachedHand
abbrev needsHalitza (closerToHer reachedHand : Bool) := closerToHer && !reachedHand

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 3 = ["שמואל", "לרב", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["לרב", "יהודה", "שיננא"]) else
  if p = «rav-mordekhai» then decide ((words.drop 19).take 2 = ["רב", "מרדכי"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 8 = ["ואת", "לא", "תעביד", "עובדא", "עד", "דמטי", "גיטא", "לידה"]) ∧
    (actedUpon true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 4 = ["הוה", "עובדא", "הכי", "ואצרכוה"]) ∧
    (needsHalitza c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CloserToHerButLost
