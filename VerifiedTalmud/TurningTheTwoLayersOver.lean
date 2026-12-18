import VerifiedTalmud.Catalog
/-! 110a:13–14. Place the meat below the sacrificial portions in the initial arrangement. Test direct contact with the fire, one condition in the liability argument. In the two-layer model turning over the stack exchanges which layer touches the fire. It helps precisely when the meat began underneath. -/
namespace Talmud.TurningTheTwoLayersOver
open Catalog

def paragraph13 : List String := ["המקריב", "קדשים:", "אמאי", "והאיכא", "חציצה"]
def paragraph14 : List String := ["אמר", "שמואל", "כשהפכן"]

def words : List String := paragraph13 ++ paragraph14
abbrev direct1304 (meatBelow flipped : Bool) := meatBelow == flipped

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 3 = ["אמאי", "והאיכא", "חציצה"]) ∧
    (direct1304 true false = false ∧ direct1304 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 3 = ["אמר", "שמואל", "כשהפכן"]) ∧
    (direct1304 b true = true ↔ direct1304 b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TurningTheTwoLayersOver
