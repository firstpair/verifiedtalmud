import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:1:1. Rabbi Eliezer prioritizes avoiding the nazir’s offering while the Sages prioritize preserving permanent sanctity.
MODEL: Model the required choice of exactly one attendant as avoiding either an offering or disturbance of a permanent consecration. The two burden flags refer to the proposed attendant.
-/
namespace Talmud.TemporarySanctityTradeoff
open Catalog

def test (v : Person) (f o p : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((f ∧ ¬o ∨ ¬f ∧ ¬p))

theorem criterion (o p : Prop) :
    test «rabbi-eliezer-b-hyrcanus» True o p ∧ ¬test «rabbi-eliezer-b-hyrcanus» False o p ↔ ¬o ∧ p := by
  simp [test] at * <;> grind

theorem boundary (o p : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» True o p ↔ test «rabbi-eliezer-b-hyrcanus» False o p) ↔ (o ↔ p) := by
  simp [test] at * <;> grind

end Talmud.TemporarySanctityTradeoff
