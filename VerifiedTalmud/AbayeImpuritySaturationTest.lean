import VerifiedTalmud.Catalog
/-! 24a:17. Treat the principle challenged by Abaye as a hypothesis. Even qualifying contact could then add no impurity to an already impure object. Given qualifying contact, a sheet already impure distinguishes the two hypotheses. The cited fragment ends before the case is decided. -/
namespace Talmud.AbayeImpuritySaturationTest
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "ומי", "אמרינן", "שבע", "ליה", "טומאה", "והתנן", "סדין", "טמא"]

def gainsImpurity (saturationRule alreadyImpure newContact : Bool) : Bool :=
  newContact && !(saturationRule && alreadyImpure)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (contact : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["ומי", "אמרינן", "שבע", "ליה", "טומאה"]) ∧
    (gainsImpurity true true contact = false) := by
  refine ⟨by decide, ?_⟩
  cases contact <;> decide

theorem consequence (impure : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 3 = ["והתנן", "סדין", "טמא"]) ∧
    (gainsImpurity true impure true ≠ gainsImpurity false impure true ↔ impure = true) := by
  refine ⟨by decide, ?_⟩
  cases impure <;> decide

end Talmud.AbayeImpuritySaturationTest
