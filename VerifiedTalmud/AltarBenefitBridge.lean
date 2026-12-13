import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:2:2. Rabbi Zeira reports Rabbi Elazar deriving the outer restriction and arguing a fortiori to the inner altar.
MODEL: Compare support for outer and inner restrictions assuming the argument from lower to higher sanctity. Treat the bridge as an explicit premise, independent of the separate derivation of cleaning.
-/
namespace Talmud.AltarBenefitBridge
open Catalog

def test (v : Person) (speaker : Person) (outer inner bridge : Prop) := v=«rav-zera» ∧ speaker=«rabbi-elazar-b-pedat» ∧ outer ∧ (bridge → (outer → inner))

theorem criterion (o i b : Prop) :
    test «rav-zera» «rabbi-elazar-b-pedat» o i b ∧ ¬i ↔ o ∧ ¬i ∧ ¬b := by
  simp [test,«rav-zera»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (b : Prop) :
    (∀ o i : Prop, test «rav-zera» «rabbi-elazar-b-pedat» o i b → i) ↔ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    exact h True False (by simp [test,k])
  · intro h o i k
    simp [test,h] at k <;> grind

end Talmud.AltarBenefitBridge
