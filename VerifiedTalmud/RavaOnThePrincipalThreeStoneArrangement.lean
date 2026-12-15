import VerifiedTalmud.Catalog
/-! 50a:7. Represent the two lateral stones and the upper stone as separate features of the arrangement. Only test the specified arrangement. Passing for an addition leaves all other conditions undecided. -/
namespace Talmud.RavaOnThePrincipalThreeStoneArrangement
open Catalog

def words : List String := ["ומרקוליס", "כה\"ג", "מי", "הוי", "והא", "תניא", "אלו", "הן", "אבני", "בית", "קוליס", "אחת", "מכאן", "ואחת", "מכאן", "ואחת", "על", "גביהן", "אמר", "רבא", "כי", "תניא", "ההיא", "בעיקר", "מרקוליס"]

abbrev teacher := «rava»
abbrev conforms (principal twoSides onTop : Bool) := !principal || (twoSides && onTop)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  false

theorem textualCase (sides : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 7 = ["אחת", "מכאן", "ואחת", "מכאן", "ואחת", "על", "גביהן"]) ∧
    (conforms true sides false = false ∧ conforms true sides true = sides) := by
  refine ⟨by decide, ?_⟩
  cases sides <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 7 = ["אמר", "רבא", "כי", "תניא", "ההיא", "בעיקר", "מרקוליס"]) ∧
    (teacher = «rava» ∧ (conforms true s t ≠ conforms false s t ↔ s = false ∨ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.RavaOnThePrincipalThreeStoneArrangement
