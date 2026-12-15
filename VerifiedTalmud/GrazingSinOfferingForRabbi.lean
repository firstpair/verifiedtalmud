import VerifiedTalmud.Catalog
/-! 97a:10. Code 0: left to die, 1: left to graze. The first flag marks Rabbi’s view, the second a lost offering; for Rabbi a lost sin-offering dies. The question is how a grazing sin-offering can be found for Rabbi at all; only one not lost grazes. The flag marks Rabbi’s view. -/
namespace Talmud.GrazingSinOfferingForRabbi
open Catalog

def words : List String := ["אלא", "רועה", "לרבי", "היכי", "משכחת", "לה"]

abbrev fate (rabbi lost : Bool) : Nat := if lost && rabbi then 0 else 1
abbrev viewOf (p : Person) : Bool := decide (p = «rabi»)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["לרבי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 2 = ["אלא", "רועה"]) ∧
    (fate (viewOf «rabi») true = 0 ∧ fate false l = 1) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 4 = ["לרבי", "היכי", "משכחת", "לה"]) ∧
    (fate r false = 1) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GrazingSinOfferingForRabbi
