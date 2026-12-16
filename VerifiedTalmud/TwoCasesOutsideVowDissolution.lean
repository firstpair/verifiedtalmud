import VerifiedTalmud.Catalog
/-! 22a:12. Firstborn sanctity arises without an ordinary vow. The proposed counterexample requires a dissoluble voluntary undertaking. The special form modeled on Samson is excluded from dissolution even when the general nazirite case would support the objection. -/
namespace Talmud.TwoCasesOutsideVowDissolution
open Catalog

def words : List String := ["ולא", "והרי", "הקדש", "בבכור", "והרי", "נזיר", "בנזיר", "שמשון"]

abbrev objection155 (ordinaryVow exemptForm : Bool) := ordinaryVow && !exemptForm

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 7).take 1 = ["שמשון"]) else
  false

theorem textualCase  :
    (inPassage «samson» = true ∧
     (words.drop 1).take 3 = ["והרי", "הקדש", "בבכור"]) ∧
    (objection155 false false = false ∧ objection155 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «samson» = true ∧
     (words.drop 4).take 4 = ["והרי", "נזיר", "בנזיר", "שמשון"]) ∧
    (objection155 v true = false ∧ objection155 v false = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoCasesOutsideVowDissolution
