import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 47b:5-7. Rabbi Eliezer’s permission for fuel is contrasted with avoiding uncertain residual flour in the first place.
MODEL: Model only the objection to burning remnants, using a flag for the availability of Rabbi Eliezer’s exception. Residue might be a remainder, so robust clearance must work under both classifications.
-/
namespace Talmud.FlourFallbackDistinction
open Catalog

def test (v : Person) (e r p f : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((r ∧ p → e ∧ f))

theorem criterion (e r f : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» e r True f ∧ test «rabbi-eliezer-b-hyrcanus» e r False f) ↔ ¬r ∨ e ∧ f := by
  simp [test] at * <;> grind

theorem boundary (r f : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» True r True f ∧ ¬test «rabbi-eliezer-b-hyrcanus» False r True f) ↔ r ∧ f := by
  simp [test] at * <;> grind

end Talmud.FlourFallbackDistinction
