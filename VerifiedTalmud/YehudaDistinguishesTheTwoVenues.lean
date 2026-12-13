import VerifiedTalmud.Catalog
/-! 35a:15. Use true for the oath and false for the vow. In the reported directions the venue matches if and only if the procedure matches. A proposed pair of venues agrees with exactly one instruction just when it assigns both procedures to the same venue. Swapping both fails both. -/
namespace Talmud.YehudaDistinguishesTheTwoVenues
open Catalog

def words : List String := ["אמר", "ליה", "רב", "יהודה", "לרב", "ירמיה", "ביראה", "אדרה", "בב\"ד", "ואשבעה", "חוץ", "לב\"ד", "וליתי", "קלא", "וליפול", "באודני", "דבעינא", "כי", "היכי", "דאעביד", "בה", "מעשה"]

def inCourt (oath : Bool) := !oath

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 2 = ["אדרה", "בב\"ד"] ∧
     (words.drop 9).take 3 = ["ואשבעה", "חוץ", "לב\"ד"]) ∧
    (inCourt a = inCourt b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 5 = ["אדרה", "בב\"ד", "ואשבעה", "חוץ", "לב\"ד"] ∧
     (words.drop 17).take 5 = ["כי", "היכי", "דאעביד", "בה", "מעשה"]) ∧
    (((a = inCourt false) ↔ b ≠ inCourt true) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YehudaDistinguishesTheTwoVenues
