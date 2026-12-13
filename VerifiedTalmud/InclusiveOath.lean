import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 22a:11. Zeira broadens the plowing oath to weekdays. Compare the final explanation of its omission in 22a:13.
MODEL: Test only the inclusive extension to a festival already covered by a prohibition.
-/
namespace Talmud.InclusiveOath
open Catalog

def extension (speaker : Person) (accepts weekday festival : Prop) :=
  speaker = «rav-zera» ∧ accepts ∧ weekday ∧ festival

theorem distinguishes (w f : Prop) :
    (extension «rav-zera» True w f ∧ ¬ extension «rav-zera» False w f) ↔ w ∧ f := by
  simp [extension]

theorem failure (f : Prop) :
    (∀ w, ¬ extension «rav-zera» True w f) ↔ ¬ f := by
  constructor
  · intro h hf; exact h True ⟨rfl,trivial,trivial,hf⟩
  · intro h w a; exact h a.2.2.2

theorem omission (accepts : Prop) :
    ¬ extension «rav-zera» accepts True True ↔ ¬ accepts := by
  simp [extension]

end Talmud.InclusiveOath
