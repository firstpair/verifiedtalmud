import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26a:18. The flags record taking the handful from a service vessel and placing it in one. Burning is left out because the cited lenient view turns on placement. Read the lenient view as satisfied by placement in a vessel alone. Only Rabbi Shimon is identified here among its two holders. -/
namespace Talmud.VesselPlacementLeniency
open Catalog

def words : List String := ["תא", "שמע", "קמצו", "שלא", "מכלי", "שרת", "וקידשו", "שלא", "בכלי", "שרת", "והעלו", "והקטירו", "שלא", "בכלי", "שרת", "פסול", "רבי", "אלעזר", "ורבי", "שמעון", "מכשירין", "במתן", "כלי"]

abbrev strict (taken placed : Bool) := taken && placed
abbrev lenient (_taken placed : Bool) := placed

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 2 = ["ורבי", "שמעון"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 16).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (t p : Bool) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 4 = ["קמצו", "שלא", "מכלי", "שרת"] ∧
     (words.drop 15).take 1 = ["פסול"]) ∧
    (strict t p = true ↔ t = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (t p : Bool) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 3 = ["מכשירין", "במתן", "כלי"]) ∧
    (strict t p ≠ lenient t p ↔ t = false ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.VesselPlacementLeniency
