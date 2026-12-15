import VerifiedTalmud.Catalog
/-! 57b:14–15. The first flag says part of the offering itself is burned, the second that part of its kind is. The baraita excludes the two loaves and the shewbread, none of which is burned. Nothing of their own body is burned, but something of their kind is, so they are included. -/
namespace Talmud.TwoLoavesAndTheProhibitionOfBurningLeaven
open Catalog

def paragraph14 : List String := ["ושתי", "הלחם", "ולחם", "הפנים", "יש", "מהן", "לאישים", "והתניא", "יצאו", "שתי", "הלחם", "ולחם", "הפנים", "שאין", "מהם", "לאישים"]
def paragraph15 : List String := ["אמר", "רב", "ששת", "אין", "מגופו", "לאישים"]

def words : List String := paragraph14 ++ paragraph15
abbrev underProhibition (partBurned kindBurned : Bool) : Bool := partBurned || kindBurned

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 17).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 8 = ["יצאו", "שתי", "הלחם", "ולחם", "הפנים", "שאין", "מהם", "לאישים"]) ∧
    (underProhibition false k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 19).take 3 = ["אין", "מגופו", "לאישים"]) ∧
    (underProhibition p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoLoavesAndTheProhibitionOfBurningLeaven
