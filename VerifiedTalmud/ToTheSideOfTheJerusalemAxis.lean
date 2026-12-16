import VerifiedTalmud.Catalog
/-! 61b:13. On the direct line to Jerusalem in the direction under discussion both prohibit the conduct. At a site to the side of the relevant axis the Rabbis permit what the first tanna prohibits. -/
namespace Talmud.ToTheSideOfTheJerusalemAxis
open Catalog

def words : List String := ["חכמים", "היינו", "ת\"ק", "איכא", "בינייהו", "צדדין"]

abbrev forbidden572 (sages side : Bool) := !(sages && side)

theorem textualCase  :
    ((words.drop 0).take 3 = ["חכמים", "היינו", "ת\"ק"]) ∧
    (forbidden572 false false = true ∧ forbidden572 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 3).take 3 = ["איכא", "בינייהו", "צדדין"]) ∧
    ((forbidden572 true s = false ∧ forbidden572 false s = true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ToTheSideOfTheJerusalemAxis
