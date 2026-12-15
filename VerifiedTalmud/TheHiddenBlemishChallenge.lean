import VerifiedTalmud.Catalog
/-! 37a:20. Model the two listed tests. In the damaged but unremoved case the cited rule distinguishes external from internal. Assume damage is present. The challenge tests an unrestricted extension and leaves the subsequent answer open. -/
namespace Talmud.TheHiddenBlemishChallenge
open Catalog

def words : List String := ["כל", "מום", "רע", "ריבויא", "הוא", "אי", "הכי", "מומין", "שבסתר", "נמי", "אלמה", "תנן", "חוטין", "החיצונות", "שנפגמו", "ושנגממו", "והפנימיות", "שנעקרו"]

abbrev cited77 (external damaged removed : Bool) := (external && damaged) || (!external && removed)

theorem textualCase (e : Bool) :
    ((words.drop 0).take 5 = ["כל", "מום", "רע", "ריבויא", "הוא"] ∧
     (words.drop 5).take 5 = ["אי", "הכי", "מומין", "שבסתר", "נמי"] ∧
     (words.drop 12).take 6 = ["חוטין", "החיצונות", "שנפגמו", "ושנגממו", "והפנימיות", "שנעקרו"]) ∧
    (cited77 e true false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    ((words.drop 13).take 5 = ["החיצונות", "שנפגמו", "ושנגממו", "והפנימיות", "שנעקרו"]) ∧
    ((cited77 true true r ≠ cited77 false true r) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheHiddenBlemishChallenge
