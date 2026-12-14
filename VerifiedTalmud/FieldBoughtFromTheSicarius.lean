import VerifiedTalmud.Catalog
/-! 55b:11–12. The owners receive a quarter of the price. After twelve months with the Sicarius the owners lose their priority. -/
namespace Talmud.FieldBoughtFromTheSicarius
open Catalog

def paragraph11 : List String := ["ב\"ד", "של", "אחריהם", "אמרו", "הלוקח", "מסיקריקון", "נותן", "לבעלים", "רביע", "אימתי", "בזמן", "שאין", "בידן", "ליקח", "אבל", "יש", "בידן", "ליקח", "הן", "קודמין", "לכל", "אדם"]
def paragraph12 : List String := ["רבי", "הושיב", "בית", "דין", "ונמנו", "שאם", "שהתה", "בפני", "סיקריקון", "שנים", "עשר", "חדש", "כל", "הקודם", "ליקח", "זכה", "אבל", "נותן", "לבעלים", "רביע:"]

def words : List String := paragraph11 ++ paragraph12
abbrev ownerShare (price : Nat) : Nat := price / 4
abbrev anyoneFirst (monthsHeld : Nat) (ownersCanBuy : Bool) : Bool := 12 ≤ monthsHeld || !ownersCanBuy

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 22).take 1 = ["רבי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["הלוקח", "מסיקריקון", "נותן", "לבעלים", "רביע"]) ∧
    (ownerShare (4 * n) = n) := by
  refine ⟨by decide, ?_⟩
  unfold ownerShare
  omega

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 7 = ["שאם", "שהתה", "בפני", "סיקריקון", "שנים", "עשר", "חדש"]) ∧
    (anyoneFirst 12 true = true ∧ anyoneFirst 11 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldBoughtFromTheSicarius
