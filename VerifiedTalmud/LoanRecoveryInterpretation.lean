import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 71a:6. Rabbi Eleazar distinguishes temporary financial decline followed by recovery from permanent decline.
MODEL: Within this homiletical contrast, track interest, decline and recovery after that decline. Model the reported resolution, not an economic forecast.
-/
namespace Talmud.LoanRecoveryInterpretation
open Catalog

def test (v : Person) (i d r : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((d → (r ↔ ¬i)) ∧ (r → d))

theorem criterion (i d r : Prop) (q : test «rabbi-elazar-b-pedat» i d r) :
    d ∧ ¬r ↔ d ∧ i := by
  simp [test] at * <;> grind

theorem boundary (i d r : Prop) (q : test «rabbi-elazar-b-pedat» i d r) :
    test «rabbi-elazar-b-pedat» (¬i) d r ↔ ¬d := by
  simp [test] at * <;> grind

end Talmud.LoanRecoveryInterpretation
