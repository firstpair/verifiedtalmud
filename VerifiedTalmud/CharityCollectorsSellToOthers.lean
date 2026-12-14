import VerifiedTalmud.Catalog
/-! 13a:14–15. The flag marks a sale to themselves. He tells Rav Yosef that he had said to sell to gentiles, in accordance with Rabbi Yehuda. -/
namespace Talmud.CharityCollectorsSellToOthers
open Catalog

def paragraph14 : List String := ["גבאי", "תמחוי", "שאין", "להם", "עניים", "לחלק", "מוכרין", "לאחרים", "ואין", "מוכרין", "לעצמן", "משום", "שנאמר", "(במדבר", "לב,", "כב)", "והייתם", "נקיים", "מה'", "ומישראל"]
def paragraph15 : List String := ["אמר", "ליה", "רב", "אדא", "בר", "מתנה", "לרב", "יוסף", "בפירוש", "אמרת", "לן", "צא", "ומוכרן", "לנכרים", "כרבי", "יהודה"]

def words : List String := paragraph14 ++ paragraph15
abbrev maySell (toThemselves : Bool) := !toThemselves
abbrev reminded (p : Person) : Option Person := if p = «rav-adda-b-matna» then some «rav-yosef-b-chiyya» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 22).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["מוכרין", "לאחרים", "ואין", "מוכרין", "לעצמן"]) ∧
    (maySell s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 8 = ["בפירוש", "אמרת", "לן", "צא", "ומוכרן", "לנכרים", "כרבי", "יהודה"]) ∧
    (reminded «rav-adda-b-matna» = some «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CharityCollectorsSellToOthers
