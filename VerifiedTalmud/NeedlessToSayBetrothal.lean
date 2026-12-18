import VerifiedTalmud.Catalog
/-! 18b:10. The flag says whether the act performs a mitzva; betrothal does not. Even that is forbidden. -/
namespace Talmud.NeedlessToSayBetrothal
open Catalog

def words : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "לארס", "דלא", "קעביד", "מצוה", "אלא", "אפילו", "לישא", "נמי", "דקא", "עביד", "מצוה", "אסור"]

abbrev forbidden2539 (mitzvaInMarrying : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["לא", "מיבעיא", "לארס", "דלא", "קעביד", "מצוה"]) ∧
    (forbidden2539 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["אלא", "אפילו", "לישא", "נמי", "דקא", "עביד", "מצוה", "אסור"]) ∧
    (forbidden2539 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedlessToSayBetrothal
