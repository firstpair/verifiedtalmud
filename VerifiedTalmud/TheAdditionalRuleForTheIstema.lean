import VerifiedTalmud.Catalog
/-! 57b:18. The first field records the Shabbat restriction from the preceding teaching. The second marks application of the bridal crown decree, which 58a excludes for the istema. The two restrictions have different grounds. The first remains in force whether or not one includes the additional exception. -/
namespace Talmud.TheAdditionalRuleForTheIstema
open Catalog

def words : List String := ["משום", "ר\"ש", "אמרו", "אף"]

abbrev rules222 (exceptionApplies : Bool) := (true, !exceptionApplies)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["משום", "ר\"ש", "אמרו", "אף"]) ∧
    (rules222 true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["משום", "ר\"ש", "אמרו", "אף"]) ∧
    ((rules222 s).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheAdditionalRuleForTheIstema
