import VerifiedTalmud.Catalog
/-! 19a:24–25. For the disputed colors neither position calls the blood definitely impure. The first field records that judgment. The answer continues on 19b. The second field distinguishes definite purity under Beit Hillel from the first tanna’s uncertainty. -/
namespace Talmud.PureOrHeldInAbeyance
open Catalog

def paragraph24 : List String := ["וב\"ה", "מטהרין", "היינו", "תנא", "קמא"]
def paragraph25 : List String := ["איכא", "בינייהו"]

def words : List String := paragraph24 ++ paragraph25
abbrev verdict114 (hillel : Bool) := if hillel then (false,true) else (false,false)

theorem textualCase  :
    ((words.drop 0).take 5 = ["וב\"ה", "מטהרין", "היינו", "תנא", "קמא"]) ∧
    ((verdict114 true).1 = (verdict114 false).1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 5).take 2 = ["איכא", "בינייהו"]) ∧
    ((verdict114 h).2 = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PureOrHeldInAbeyance
