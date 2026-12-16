import VerifiedTalmud.Catalog
/-! 63b:20–21. The verse about Midian directly addresses corpse impurity. The flag for analogy records an accepted extension beyond that context. Rava invokes a verbal analogy. The opening of 64a identifies the shared word as vessel. -/
namespace Talmud.FromMidianByVerbalAnalogy
open Catalog

def paragraph20 : List String := ["א\"ל", "ההוא", "מרבנן", "לרבא", "ההוא", "במדין", "כתיב"]
def paragraph21 : List String := ["א\"ל", "גמר"]

def words : List String := paragraph20 ++ paragraph21
abbrev scope183 (corpse analogy : Bool) := corpse || analogy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["ההוא", "במדין", "כתיב"]) ∧
    (scope183 c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 2 = ["א\"ל", "גמר"]) ∧
    (scope183 false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FromMidianByVerbalAnalogy
