import VerifiedTalmud.Catalog
/-! 25b:1. Ravin introduces Rabbi Yoḥanan’s teaching at the end of 25a. The clause adds bloodshed to two exceptions to the permission under discussion. The new entry excludes a case the incomplete list would leave unaddressed. -/
namespace Talmud.TheThirdExceptionInRavinsReport
open Catalog

def words : List String := ["ושפיכות", "דמים"]

abbrev earlier772 := ["idolatry", "forbidden relations"]
abbrev excluded772 := earlier772 ++ ["bloodshed"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ושפיכות", "דמים"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 2 = ["ושפיכות", "דמים"]) ∧
    (excluded772.length = 3 ∧ excluded772.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : String) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 2 = ["ושפיכות", "דמים"]) ∧
    ((x ∈ excluded772 ∧ x ∉ earlier772) ↔ x = "bloodshed") := by
  refine ⟨by decide, ?_⟩
  simp [excluded772, earlier772] <;> grind

end Talmud.TheThirdExceptionInRavinsReport
