import VerifiedTalmud.Catalog
/-! 56b:12. Use thousands of cubits for length, giving millions of square cubits for area. Each strip extends two units. Four disjoint two-by-two corners join the strips to fill the expanded square outside the city. -/
namespace Talmud.AbayeCountsSidesAndCorners
open Catalog

def words : List String := ["אביי", "אמר", "משכחת", "לה", "נמי", "במתא", "דהויא", "אלפא", "באלפא", "תחומין", "כמה", "הוו", "תמניא", "קרנות", "כמה", "הוי", "שיתסר"]

abbrev strips (s d : Nat) := 4 * s * d
abbrev corners (d : Nat) := 4 * d * d

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["במתא", "דהויא", "אלפא", "באלפא"] ∧
     (words.drop 9).take 4 = ["תחומין", "כמה", "הוו", "תמניא"]) ∧
    (strips 1 2 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["קרנות", "כמה", "הוי", "שיתסר"]) ∧
    (corners 2 = 16 ∧ corners 2 = 2 * strips 1 2 ∧ corners 2 + strips 1 2 + 1 = 5 * 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeCountsSidesAndCorners
