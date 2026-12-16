import VerifiedTalmud.Catalog
/-! 33a:17. His objection continues on 33b. The first report accepts distribution over several places. Rava objects that the speckled appearance impairs beauty. Fix excess berries of contrasting color. The comparison concerns the initial report before the wording is revised. -/
namespace Talmud.RavasObjectionToScatteredBerries
open Catalog

def words : List String := ["א\"ל", "רבא"]

abbrev dispute210 (scattered : Bool) := (scattered, false)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["א\"ל", "רבא"]) ∧
    (dispute210 true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["א\"ל", "רבא"]) ∧
    ((dispute210 s).1 ≠ (dispute210 s).2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavasObjectionToScatteredBerries
