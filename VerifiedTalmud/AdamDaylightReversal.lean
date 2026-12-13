import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 8a:7-9. Adam’s fear as days shorten is answered by seeing daylight increase. The objection distinguishes having seen short days from having seen days this short.
MODEL: Use three daylight lengths around the observed minimum. Compare this local reversal with continual decrease, without asserting astronomical facts.
-/
namespace Talmud.AdamDaylightReversal
open Catalog

def test (v : Person) (earlier shortest later : Nat) := v=«adam» ∧ shortest<earlier ∧ shortest<later

theorem criterion (e s l : Nat) :
    test «adam» e s l ↔ s<min e l := by
  simp [test] at * <;> grind

theorem boundary (e s l : Nat) (_h : test «adam» e s l) :
    (e-s=l-s) ↔ e=l := by
  simp [test] at * <;> grind

end Talmud.AdamDaylightReversal
