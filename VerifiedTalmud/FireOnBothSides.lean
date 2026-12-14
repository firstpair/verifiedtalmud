import VerifiedTalmud.Catalog
/-! 64b:9. Count one fire on each side of the row of bricks. Use positions on one line with the row of bricks between the fires. -/
namespace Talmud.FireOnBothSides
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אינו", "חייב", "עד", "שיעבירנו", "דרך", "העברה", "היכי", "דמי", "אמר", "אביי", "שרגא", "דליבני", "במיצעי", "נורא", "מהאי", "גיסא", "ונורא", "מהאי", "גיסא"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase (l r : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 6 = ["נורא", "מהאי", "גיסא", "ונורא", "מהאי", "גיסא"]) ∧
    (l = 1 → r = 1 → l + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l m r : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["שרגא", "דליבני", "במיצעי"]) ∧
    (l < m → m < r → l < r ∧ l ≠ r) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FireOnBothSides
