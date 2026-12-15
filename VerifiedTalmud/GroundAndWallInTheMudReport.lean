import VerifiedTalmud.Catalog
/-! 141a:10. Compare the names on either side of the attribution marker. Preserve both readings without identifying a joint ruling. Restrict to the statement about mud on a foot and the two named surfaces. Both attribution variants transmit the same contrast. -/
namespace Talmud.GroundAndWallInTheMudReport
open Catalog

def words : List String := ["אמר", "אביי", "ואיתימא", "רב", "יהודה", "טיט", "שע\"ג", "רגלו", "מקנחו", "בקרקע", "ואין", "מקנחו", "בכותל"]

abbrev attributed := ["אביי","רב יהודה"]
abbrev allowed (wall : Bool) := !wall

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["אמר", "אביי", "ואיתימא", "רב", "יהודה"]) ∧
    (words.take 5 = ["אמר","אביי","ואיתימא","רב","יהודה"] ∧ attributed.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 5 = ["מקנחו", "בקרקע", "ואין", "מקנחו", "בכותל"]) ∧
    (allowed w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GroundAndWallInTheMudReport
