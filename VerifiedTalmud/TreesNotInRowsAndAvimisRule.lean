import VerifiedTalmud.Catalog
/-! 24a:6. The first flag marks trees planted in rows, the second following Rav Naḥman; people carried among trees not in rows. Mar Yehuda has no catalog entry. The first flag marks Avimi’s view, the second Rav Naḥman’s, which he holds. -/
namespace Talmud.TreesNotInRowsAndAvimisRule
open Catalog

def words : List String := ["מר", "יהודה", "אקלע", "לבי", "רב", "הונא", "בר", "יהודה", "חזנהו", "להנהו", "דלא", "עבידי", "אצטבלאות", "וקא", "מטלטלי", "בגוייהו", "אמר", "ליה", "לא", "סבר", "לה", "מר", "להא", "דאבימי", "אמר", "ליה", "אנא", "כרב", "נחמן", "סבירא", "לי"]

abbrev carryingAllowed (rowsPlanted followsNahman : Bool) := rowsPlanted || followsNahman
abbrev followsAvimi (avimiView nahmanView : Bool) := avimiView && !nahmanView

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 4).take 5 = ["רב", "הונא", "בר", "יהודה", "חזנהו"]) else
  if p = «avimi» then decide ((words.drop 22).take 2 = ["להא", "דאבימי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 3 = ["כרב", "נחמן", "סבירא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 6 = ["דלא", "עבידי", "אצטבלאות", "וקא", "מטלטלי", "בגוייהו"]) ∧
    (carryingAllowed false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 26).take 5 = ["אנא", "כרב", "נחמן", "סבירא", "לי"]) ∧
    (followsAvimi a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TreesNotInRowsAndAvimisRule
