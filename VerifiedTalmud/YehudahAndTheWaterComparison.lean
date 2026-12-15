import VerifiedTalmud.Catalog
/-! 87b:1. The first view asks whether the blood requiring covering would remain recognizable if the other blood were water. Assume some blood requiring covering is present. The two tests diverge exactly when the water comparison would fail. -/
namespace Talmud.YehudahAndTheWaterComparison
open Catalog

def words : List String := ["או", "בדם", "החיה", "רואין", "אותו", "כאילו", "הן", "מים", "רבי", "יהודה", "אומר", "אין", "דם", "מבטל", "דם"]

abbrev cover (yehudah visibleIfWater : Bool) := yehudah || visibleIfWater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["רואין", "אותו", "כאילו", "הן", "מים"]) ∧
    (cover false v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["אין", "דם", "מבטל", "דם"]) ∧
    ((cover true v ≠ cover false v) ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.YehudahAndTheWaterComparison
