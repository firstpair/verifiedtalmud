import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32b:13. The first flag marks the judge’s own error in counting, the second an extra lash that killed. Rav Shimi of Neharde’a explains that the judge himself miscounted, so the agent’s killing was wholly unwitting and he is exiled. Without an extra lash the death is not caused by the agent’s error at all, whatever the judge counted. -/
namespace Talmud.JudgeMiscountedTheLashes
open Catalog

def words : List String := ["אלא", "אמר", "רב", "שימי", "מנהרדעא", "דטעה", "דיינא", "גופיה"]

abbrev agentExiled (judgeErred extraLash : Bool) : Bool := extraLash && judgeErred

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-of-nehardea» then decide ((words.drop 2).take 3 = ["רב", "שימי", "מנהרדעא"]) else
  false

theorem textualCase  :
    (inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 5).take 3 = ["דטעה", "דיינא", "גופיה"]) ∧
    (agentExiled true true = true ∧ agentExiled false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 0).take 5 = ["אלא", "אמר", "רב", "שימי", "מנהרדעא"]) ∧
    (agentExiled j false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.JudgeMiscountedTheLashes
