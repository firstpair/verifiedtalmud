import VerifiedTalmud.Catalog
/-! 26b:1. Rav Sheshet assigns the first mishna to Rabbi Eliezer and the second to the Rabbis. With no separate mention of the house their conclusions differ. Assume the courtyard is relinquished. Express inclusion of the house removes the question of implicit scope. -/
namespace Talmud.DoesTheHouseFollowTheCourtyard
open Catalog

def words : List String := ["הא", "ר\"א", "והא", "רבנן"]

abbrev house220 (eliezer explicitHouse : Bool) := eliezer || explicitHouse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["הא", "ר\"א", "והא", "רבנן"]) ∧
    (house220 e false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["הא", "ר\"א", "והא", "רבנן"]) ∧
    (house220 true h = house220 false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DoesTheHouseFollowTheCourtyard
