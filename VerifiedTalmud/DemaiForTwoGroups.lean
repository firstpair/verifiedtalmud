import VerifiedTalmud.Catalog
/-! 17b:8. Use the poor and quartered soldiers as the two coordinates in Rav Huna’s report. True denotes permission to feed demai. Compare the two coordinates separately, preserving the order of the cited baraita. -/
namespace Talmud.DemaiForTwoGroups
open Catalog

def words : List String := ["ומדמאי:", "דתנן", "מאכילין", "את", "העניים", "דמאי", "ואת", "אכסניא", "דמאי", "אמר", "רב", "הונא", "תנא", "בית", "שמאי", "אומרים", "אין", "מאכילין", "את", "העניים", "דמאי", "ואת", "אכסניא", "דמאי", "ובית", "הלל", "אומרים", "מאכילין", "את", "העניים", "דמאי", "ואת", "אכסניא", "דמאי:"]

abbrev initialRule := [true,true]
abbrev schoolRule (hillel : Bool) := [hillel,hillel]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 10).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 7 = ["מאכילין", "את", "העניים", "דמאי", "ואת", "אכסניא", "דמאי"] ∧
     (words.drop 9).take 4 = ["אמר", "רב", "הונא", "תנא"]) ∧
    (schoolRule h = initialRule ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 13).take 8 = ["בית", "שמאי", "אומרים", "אין", "מאכילין", "את", "העניים", "דמאי"] ∧
     (words.drop 24).take 10 = ["ובית", "הלל", "אומרים", "מאכילין", "את", "העניים", "דמאי", "ואת", "אכסניא", "דמאי:"]) ∧
    ((schoolRule true)[0]? ≠ (schoolRule false)[0]? ∧ (schoolRule true)[1]? ≠ (schoolRule false)[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DemaiForTwoGroups
