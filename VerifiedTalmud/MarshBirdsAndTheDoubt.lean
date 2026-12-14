import VerifiedTalmud.Catalog
/-! 62b:4. One kind is permitted and one forbidden. Ravina’s added remark about lashes is not modeled. Index the three birds 0, 1 and 2 in the order named. Status 1 is permitted, 0 forbidden and 2 doubtful. -/
namespace Talmud.MarshBirdsAndTheDoubt
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "הני", "כרזי", "דבי", "חילפי", "שרו", "ודבי", "כרבי", "אסירי", "אמר", "רבינא", "ומלקינן", "עלייהו", "משום", "שרץ", "העוף", "ואמר", "רב", "יהודה", "צרדא", "שרי", "ברדא", "אסיר", "וסימניך", "בר", "מיניה", "מרדא", "ספקא"]

abbrev status (n : Nat) : Nat := if n = 0 then 1 else if n = 1 then 0 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 6 = ["דבי", "חילפי", "שרו", "ודבי", "כרבי", "אסירי"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 4 = ["צרדא", "שרי", "ברדא", "אסיר"] ∧
     (words.drop 28).take 2 = ["מרדא", "ספקא"]) ∧
    (status 0 = 1 ∧ status 1 = 0 ∧ status 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarshBirdsAndTheDoubt
