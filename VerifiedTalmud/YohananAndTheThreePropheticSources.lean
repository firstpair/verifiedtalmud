import VerifiedTalmud.Catalog
/-! 137b:1. Rabbi Yohanan describes the tradition and is distinguished from those named as its source. The collective attribution does not specify a chain of transmission from one prophet to another. -/
namespace Talmud.YohananAndTheThreePropheticSources
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן", "מפי", "שמועה", "אמרה", "מפי", "חגי", "זכריה", "ומלאכי:"]

abbrev sources56 := [«haggai»,«zechariah»,«malachi»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «haggai» then decide ((words.drop 7).take 1 = ["חגי"]) else
  if p = «zechariah» then decide ((words.drop 8).take 1 = ["זכריה"]) else
  if p = «malachi» then decide ((words.drop 9).take 1 = ["ומלאכי:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 0).take 6 = ["אמר", "ר'", "יוחנן", "מפי", "שמועה", "אמרה"]) ∧
    («rabbi-yochanan-b-napacha» ∉ sources56) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 6).take 4 = ["מפי", "חגי", "זכריה", "ומלאכי:"]) ∧
    (sources56.length = 3 ∧ sources56.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheThreePropheticSources
