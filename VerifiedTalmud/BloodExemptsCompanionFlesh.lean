import VerifiedTalmud.Catalog
/-! 111b:18. Exempts its flesh. Also. -/
namespace Talmud.BloodExemptsCompanionFlesh
open Catalog

def words : List String := ["כשם", "שדמה", "פוטר", "את", "בשרה", "כך", "היא", "פוטרת", "את", "בשר", "חבירתה:"]

abbrev exempts4980 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["כשם", "שדמה", "פוטר", "את", "בשרה"]) ∧
    (exempts4980 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["כך", "היא", "פוטרת", "את", "בשר", "חבירתה:"]) ∧
    (exempts4980 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodExemptsCompanionFlesh
