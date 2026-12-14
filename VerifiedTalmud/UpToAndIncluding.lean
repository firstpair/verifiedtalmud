import VerifiedTalmud.Catalog
/-! 58b:21–23. Let l be the stated limit and x a size in the same unit. The flag marks the bean-sized measure for stains. -/
namespace Talmud.UpToAndIncluding
open Catalog

def paragraph21 : List String := ["לימא", "בעד", "ועד", "בכלל", "קא", "מיפלגי", "דרב", "הונא", "סבר", "עד", "ולא", "עד", "בכלל", "ורב", "חסדא", "סבר", "עד", "ועד", "בכלל"]
def paragraph22 : List String := ["אמר", "לך", "רב", "הונא", "איכא", "עד", "ועד", "בכלל", "ואיכא", "עד", "ולא", "עד", "בכלל", "והכא", "לחומרא", "והכא", "לחומרא"]
def paragraph23 : List String := ["ורב", "חסדא", "אמר", "לך", "בעלמא", "אימא", "לך", "לחומרא", "אמרינן", "לקולא", "לא", "אמרינן", "והכא", "כדרבי", "אבהו", "דא\"ר", "אבהו", "כל", "שיעורי", "חכמים", "להחמיר", "חוץ", "מכגריס", "של", "כתמים", "להקל"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev stringent (stain : Bool) := !stain

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 14).take 1 = ["חסדא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 50).take 1 = ["אבהו"]) else
  false

theorem textualCase (x l : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 4 = ["עד", "ולא", "עד", "בכלל"] ∧
     (words.drop 16).take 3 = ["עד", "ועד", "בכלל"]) ∧
    ((x ≤ l ∧ ¬ x < l) ↔ x = l) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 53).take 9 = ["כל", "שיעורי", "חכמים", "להחמיר", "חוץ", "מכגריס", "של", "כתמים", "להקל"]) ∧
    (stringent s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.UpToAndIncluding
