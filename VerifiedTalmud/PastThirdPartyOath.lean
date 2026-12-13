import VerifiedTalmud.Catalog
/-! 25a:17–18. Hold falsity and the other conditions fixed. Compare the two necessary tests. -/
namespace Talmud.PastThirdPartyOath
open Catalog

def words : List String := ["שאזרוק", "צרור", "לים", "ושלא", "אזרוק:", "איתמר", "שבועה", "שזרק", "פלוני", "צרור", "לים", "ושלא", "זרק", "רב", "אמר", "חייב", "ושמואל", "אמר", "פטור"]

def passes (p : Person) (opposite future : Bool) :=
  if p = «rav» then opposite else if p = «shmuel-(amora)» then future else false
theorem difference (o f : Bool) : passes «rav» o f ≠ passes «shmuel-(amora)» o f ↔ o ≠ f := by
  cases o <;> cases f <;> decide
theorem precise (o f : Bool) : passes «rav» o f = true ∧ passes «shmuel-(amora)» o f = false ↔
    o = true ∧ f = false := by cases o <;> cases f <;> decide
theorem thirdParty : passes «rav» true false = true ∧ passes «shmuel-(amora)» true false = false ∧
    words[15]? = some "חייב" ∧ words[18]? = some "פטור" := by decide

end Talmud.PastThirdPartyOath
