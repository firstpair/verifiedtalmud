import VerifiedTalmud.Catalog
import VerifiedTalmud.RavaOnTheBellAndItsClapper
/-! 58b:14. Compare Rava’s objection at 58b:10 with the heading at the page break. The objection treats the detached unit as broken. Read the heading with its continuation at 59a:1. Striking earthenware supplies the alternative sound source. Compare capacity for sound with the earlier intact-unit test. -/
namespace Talmud.RavaReturnsToTheBell
open Catalog

def words : List String := ["אלא", "אמר", "רבא"]

abbrev sound1293 (attached earthenware : Bool) := attached || earthenware
abbrev unit1293 := Talmud.RavaOnTheBellAndItsClapper.intact true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) ∧
    (Talmud.RavaOnTheBellAndItsClapper.inPassage «rava» = true ∧ unit1293 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 2 = ["אמר", "רבא"]) ∧
    (sound1293 a e ≠ unit1293 a ↔ a = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

end Talmud.RavaReturnsToTheBell
