import VerifiedTalmud.Catalog
/-! 62b:15. The numbers encode the relevant profiles of the two Shabbat additional offerings. Equality is required at the outset. The comparison is symmetric and does not determine validity after the fact. -/
namespace Talmud.MatchingTheTwoAdditionalLambs
open Catalog

def words : List String := ["מוספין", "של", "שבת", "ודאי", "צריכין", "שיהיו", "שניהן", "שוין"]

abbrev matching311 (a b : Nat) := a = b

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 8 = ["מוספין", "של", "שבת", "ודאי", "צריכין", "שיהיו", "שניהן", "שוין"]) ∧
    (matching311 a b ↔ a ≤ b ∧ b ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold matching311
  omega

theorem consequence (a b : Nat) :
    ((words.drop 4).take 4 = ["צריכין", "שיהיו", "שניהן", "שוין"]) ∧
    (¬ matching311 a b → ¬ matching311 b a) := by
  refine ⟨by decide, ?_⟩
  unfold matching311
  omega

end Talmud.MatchingTheTwoAdditionalLambs
