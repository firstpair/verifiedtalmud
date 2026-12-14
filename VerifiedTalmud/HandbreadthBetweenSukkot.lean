import VerifiedTalmud.Catalog
/-! 10a:4–5. Measure the gap in handbreadths. With a handbreadth and a fit upper sukka, the lower one is unfit; with less, the roofs count together. A tent of a handbreadth by a handbreadth with a height of a handbreadth brings impurity; below that height it does not. -/
namespace Talmud.HandbreadthBetweenSukkot
open Catalog

def paragraph4 : List String := ["כמה", "יהא", "בין", "סוכה", "לסוכה", "ותהא", "תחתונה", "פסולה"]
def paragraph5 : List String := ["אמר", "רב", "הונא", "טפח", "שכן", "מצינו", "באהלי", "טומאה", "טפח", "(דתניא)", "טפח", "על", "טפח", "ברום", "טפח", "מביא", "את", "הטומאה", "וחוצץ", "בפני", "הטומאה", "אבל", "פחות", "מרום", "טפח", "לא", "מביא", "ולא", "חוצץ"]

def words : List String := paragraph4 ++ paragraph5
abbrev lowerUnfit (gap : Nat) (upperFit : Bool) : Bool := decide (1 ≤ gap) && upperFit
abbrev isTent (w l h : Nat) : Bool := decide (1 ≤ w) && decide (1 ≤ l) && decide (1 ≤ h)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 4 = ["אמר", "רב", "הונא", "טפח"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 8 = ["כמה", "יהא", "בין", "סוכה", "לסוכה", "ותהא", "תחתונה", "פסולה"]) ∧
    (lowerUnfit 1 true = true ∧ lowerUnfit 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 18).take 8 = ["טפח", "על", "טפח", "ברום", "טפח", "מביא", "את", "הטומאה"]) ∧
    (isTent 1 1 1 = true ∧ isTent 1 1 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandbreadthBetweenSukkot
