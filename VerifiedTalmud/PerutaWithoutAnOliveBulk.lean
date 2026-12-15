import VerifiedTalmud.Catalog
/-! 33a:4. Rav Pappa suggests that Rabbi holds like Abba Shaul, for whom the measure is the value of a peruta even without an olive-bulk. View 0 is the Rabbis (an olive-bulk), view 1 Abba Shaul; the flags mark the value of a peruta and an olive-bulk. On Abba Shaul’s view the eater who consumed a peruta’s worth is liable whether or not it was an olive-bulk. -/
namespace Talmud.PerutaWithoutAnOliveBulk
open Catalog

def words : List String := ["ומתקיף", "לה", "רב", "פפא", "ממאי", "דרבי", "כרבנן", "סבירא", "ליה", "דילמא", "כאבא", "שאול", "סבירא", "ליה", "דאמר", "יש", "בה", "שוה", "פרוטה", "אע\"ג", "דלית", "בה", "כזית"]

abbrev liable (view : Nat) (worthPeruta hasOlive : Bool) : Bool := if view = 0 then hasOlive else worthPeruta

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abba-shaul» then decide ((words.drop 10).take 2 = ["כאבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 14).take 5 = ["דאמר", "יש", "בה", "שוה", "פרוטה"]) ∧
    (liable 1 true false = true ∧ liable 0 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 10).take 4 = ["כאבא", "שאול", "סבירא", "ליה"]) ∧
    (liable 1 true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PerutaWithoutAnOliveBulk
