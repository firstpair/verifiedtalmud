import VerifiedTalmud.Catalog

namespace Talmud.BasketInference
open Catalog

/- SOURCE: Niddah 3b:4–5.
MODELING: Model the objection from the basket and Shammai’s answer in the first version only. Use a base as the distinction relevant to possible earlier retention. Record whether the analogy supports retroactivity, without a physiological claim. -/

def inference (p : Person) (found base : Prop) :=
  found ∧ (p=Person.hillel ∨ base)

theorem gap (f b : Prop) :
    (inference Person.hillel f b ∧ ¬inference Person.shammai f b) ↔ f ∧ ¬b := by
  have h : Person.shammai ≠ Person.hillel := by decide
  unfold inference
  grind

theorem concession (b : Prop) :
    (∀ f, inference Person.shammai f b ↔ inference Person.hillel f b) ↔ b := by
  have h : Person.shammai ≠ Person.hillel := by decide
  constructor
  · intro a
    simpa [inference,h] using a True
  · unfold inference
    grind

theorem countermodel :
    ¬∃ g : Prop → Prop, ∀ f b, g (inference Person.hillel f b) ↔ inference Person.shammai f b := by
  rintro ⟨g,h⟩
  have x := h True True
  have y := h True False
  have n : Person.shammai ≠ Person.hillel := by decide
  simp [inference,n] at x y
  contradiction

end Talmud.BasketInference
