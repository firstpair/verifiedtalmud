import VerifiedTalmud.Catalog
/-! 60a:1–2. The first flag says the goods are wine, the second that mixing improves them. Produce is not wine, so new may not be mixed with old, all the more so when the prices differ. The first flag says the goods are wine, the second that mixing improves them. Strong wine may be mixed with weak because it enhances it; sediment may not be mixed in. -/
namespace Talmud.StrongWineWithWeakButNotOldWithNew
open Catalog

def paragraph1 : List String := ["ואין", "צריך", "לומר", "חדשים", "בישנים"]
def paragraph2 : List String := ["באמת", "אמרו", "ביין", "התירו", "לערב", "קשה", "ברך", "מפני", "שהוא", "משביחו", "אין", "מערבין", "שמרי", "יין", "ביין", "אבל", "נותן", "לו", "את", "שמריו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayMix (isWine enhances : Bool) : Bool := isWine && enhances

theorem textualCase (e : Bool) :
    ((words.drop 0).take 5 = ["ואין", "צריך", "לומר", "חדשים", "בישנים"]) ∧
    (mayMix false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 8).take 7 = ["התירו", "לערב", "קשה", "ברך", "מפני", "שהוא", "משביחו"]) ∧
    (mayMix true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.StrongWineWithWeakButNotOldWithNew
