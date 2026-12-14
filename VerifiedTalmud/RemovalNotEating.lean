import VerifiedTalmud.Catalog
/-! 13a:10. The flags mark the removal of leaven and its eating. The suggestion was that it covers eating too. The ruling concerns removal only, not eating. -/
namespace Talmud.RemovalNotEating
open Catalog

def words : List String := ["מאי", "לאו", "אפילו", "לאכול", "אמר", "רב", "פפא", "משמיה", "דרבא", "לא", "לבער"]

abbrev rulingApplies (removal eating : Bool) : Bool := removal && !eating

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["מאי", "לאו", "אפילו", "לאכול"]) ∧
    (rulingApplies true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 2 = ["לא", "לבער"]) ∧
    (rulingApplies r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RemovalNotEating
