import VerifiedTalmud.Catalog
/-! 62b:1–2. For Rav Huna the baraita counts grandchildren only to complete: one living child together with a grandchild from a dead child makes up the requirement of two, while one alone does not. Then he has not fulfilled the mitzva of procreation, even with two; the Gemara calls this a refutation of Rav Huna. -/
namespace Talmud.GrandchildrenAreLikeChildren
open Catalog

def paragraph1 : List String := ["בני", "בנים", "הרי", "הן", "כבנים", "כי", "תניא", "ההיא", "להשלים"]
def paragraph2 : List String := ["מיתיבי", "בני", "בנים", "הרי", "הם", "כבנים", "מת", "אחד", "מהם", "או", "שנמצא", "סריס", "לא", "קיים", "פריה", "ורביה", "תיובתא", "דרב", "הונא", "תיובתא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fulfilled (living : Nat) (deadOrEunuch : Bool) : Bool := decide (living ≥ 2) && !deadOrEunuch

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 27).take 1 = ["הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 4 = ["כי", "תניא", "ההיא", "להשלים"]) ∧
    (fulfilled (1 + 1) false = true ∧ fulfilled 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 15).take 10 = ["מת", "אחד", "מהם", "או", "שנמצא", "סריס", "לא", "קיים", "פריה", "ורביה"]) ∧
    (fulfilled 2 true = false ∧ fulfilled 2 false = true ∧ fulfilled 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrandchildrenAreLikeChildren
