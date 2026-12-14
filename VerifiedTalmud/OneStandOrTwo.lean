import VerifiedTalmud.Catalog
/-! 56b:12–13. The prayer leader before Rava mentioned a second stand, which fits the Rabbis. With one stand the bull’s blood must be lifted first. Rava therefore corrects the order to match the second stand. -/
namespace Talmud.OneStandOrTwo
open Catalog

def paragraph12 : List String := ["ההוא", "דנחית", "קמיה", "דרבא", "אמר", "יצא", "והניחו", "על", "כן", "שני", "שבהיכל", "נטל", "דם", "הפר", "והניח", "דם", "השעיר"]
def paragraph13 : List String := ["אמר", "ליה", "חדא", "כרבנן", "וחדא", "כרבי", "יהודה", "אימא", "הניח", "דם", "השעיר", "ונטל", "דם", "הפר"]

def words : List String := paragraph12 ++ paragraph13
abbrev standsInSanctuary (yehuda : Bool) : Nat := if yehuda then 1 else 2
abbrev putDownFirst (stands : Nat) : Bool := decide (2 ≤ stands)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["דרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["יצא", "והניחו", "על", "כן", "שני", "שבהיכל"]) ∧
    (standsInSanctuary false = 2 ∧ standsInSanctuary true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 7 = ["אימא", "הניח", "דם", "השעיר", "ונטל", "דם", "הפר"]) ∧
    (putDownFirst (standsInSanctuary false) = true ∧ putDownFirst (standsInSanctuary true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneStandOrTwo
