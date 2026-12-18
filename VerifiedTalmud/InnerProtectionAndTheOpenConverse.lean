import VerifiedTalmud.Catalog
/-! 46a:13. With the outer membrane perforated, protection in this model depends on the intact inner membrane. Rabba’s illustration continues on 46b. Vary only whether an intact exterior suffices. The two extensions agree on the case cited here and differ precisely on the converse raised in 46b:1. -/
namespace Talmud.InnerProtectionAndTheOpenConverse
open Catalog

def words : List String := ["פשיטא", "אי", "אינקיב", "עילאה", "ולא", "אינקיב", "תתאה", "תתאה", "מגין", "כדרבה", "דאמר", "רבה", "האי", "ריאה", "דאגליד"]

abbrev protected1630 (outerHole innerHole converse : Bool) := !innerHole || (!outerHole && converse)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 2 = ["דאמר", "רבה"]) else
  false

theorem textualCase (i c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 8 = ["אי", "אינקיב", "עילאה", "ולא", "אינקיב", "תתאה", "תתאה", "מגין"]) ∧
    (protected1630 true i c = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

theorem consequence (o i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 9).take 6 = ["כדרבה", "דאמר", "רבה", "האי", "ריאה", "דאגליד"]) ∧
    (protected1630 o i true ≠ protected1630 o i false ↔ o = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases i <;> decide

end Talmud.InnerProtectionAndTheOpenConverse
