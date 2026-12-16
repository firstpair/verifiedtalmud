import VerifiedTalmud.Catalog
/-! 86b:1–2. The model tracks this specific argument from the minority together with the prior presumption. The reply rejects the transfer. Failure of this argument leaves other grounds for permission open. -/
namespace Talmud.TheMinorityAndThePresumption
open Catalog

def paragraph1 : List String := ["סמוך", "מיעוטא", "לחזקה", "ואיתרע", "ליה", "רובא"]
def paragraph2 : List String := ["אם", "אמרו", "ספק", "טומאה", "לטהר", "יאמרו", "ספק", "איסור", "להתיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev supported404 (purity minority prior : Bool) := purity && minority && prior

theorem textualCase (m p : Bool) :
    ((words.drop 0).take 6 = ["סמוך", "מיעוטא", "לחזקה", "ואיתרע", "ליה", "רובא"]) ∧
    (supported404 true m p = true ↔ m = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (m p : Bool) :
    ((words.drop 6).take 9 = ["אם", "אמרו", "ספק", "טומאה", "לטהר", "יאמרו", "ספק", "איסור", "להתיר"]) ∧
    (supported404 false m p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.TheMinorityAndThePresumption
