import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 4a:3. The fish analogy introduces Ḥanina the deputy’s warning about society without fear of government.
MODEL: Represent the warning as a one-way conditional on a pair of unequal ranks. Avoid assuming that fear guarantees peace.
-/
namespace Talmud.GovernmentFearCounterfactual
open Catalog

def test (v : Person) (fear conflict : Prop) (first second : Nat) := v=«rabbi-hanina-segan-hakohanim» ∧ (¬fear → first≠second → conflict)

theorem criterion (a b : Nat) :
    (∀ f : Prop, test «rabbi-hanina-segan-hakohanim» f False a b → f) ↔ a≠b := by
  constructor
  · intro h k
    exact h False (by simp [test,k])
  · simp [test] <;> grind

theorem boundary (a b : Nat) :
    test «rabbi-hanina-segan-hakohanim» True True a b ∧ test «rabbi-hanina-segan-hakohanim» True False a b := by
  simp [test] at * <;> grind

end Talmud.GovernmentFearCounterfactual
