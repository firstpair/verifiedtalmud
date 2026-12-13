import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 115a:8-10. Rava reads Nehemiah’s regional reference as explaining his absence rather than extending the witness rule to wartime.
MODEL: Compare scope of the two readings as evidence for accepting one witness. Silence under Rava’s reading does not decide wartime law.
-/
namespace Talmud.NehemiahRegionalEvidence
open Catalog

def test (v : Person) (reader : Person) (broad war : Prop) := v=«nechamiah-of-beit-deli» ∧ reader=«rava» ∧ (broad ∨ ¬war)

theorem criterion (w : Prop) :
    test «nechamiah-of-beit-deli» «rava» True w ∧ ¬test «nechamiah-of-beit-deli» «rava» False w ↔ w := by
  simp [test,«nechamiah-of-beit-deli»,«rava»] at * <;> grind

theorem boundary (b : Prop) :
    (∀ w : Prop, test «nechamiah-of-beit-deli» «rava» b w) ↔ b := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h w
    simp [test,h]

end Talmud.NehemiahRegionalEvidence
