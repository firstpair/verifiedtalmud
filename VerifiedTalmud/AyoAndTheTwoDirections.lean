import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14b:2. The citation introduces Ayo’s report of Rabbi Yehuda at 14b:3. Follow Rabbi Yohanan at 14b:5 and test arrivals already fixed when the condition was made. Assume one possible lecture on each side. If both have arrived, leaving the choice until later requires the very retroactive designation at issue. -/
namespace Talmud.AyoAndTheTwoDirections
open Catalog

def words : List String := ["אלא", "מדתני", "איו"]

abbrev fixed2132 (east west : Bool) := east != west

def inPassage (p : Person) : Bool :=
  if p = «ayo-eruv» then decide ((words.drop 2).take 1 = ["איו"]) else
  false

theorem textualCase (e w : Bool) :
    (inPassage «ayo-eruv» = true ∧
     (words.drop 0).take 3 = ["אלא", "מדתני", "איו"]) ∧
    (fixed2132 e w = true ↔ (e = true ∧ w = false) ∨ (e = false ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence (e w : Bool) :
    (inPassage «ayo-eruv» = true ∧
     (words.drop 0).take 3 = ["אלא", "מדתני", "איו"]) ∧
    (((e || w) = true ∧ fixed2132 e w = false) ↔ e = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.AyoAndTheTwoDirections
