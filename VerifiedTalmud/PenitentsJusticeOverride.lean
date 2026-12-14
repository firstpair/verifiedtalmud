import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 119a:5. Resh Lakish reports the interpretation of the outstretched hand receiving penitents.
MODEL: Model the singular-hand interpretation by separating strict admissibility from an additional path via repentance. Restrict the model to the two proposed grounds without assigning an ordinal to Yehuda Nesia.
-/
namespace Talmud.PenitentsJusticeOverride
open Catalog

def test (v : Person) (s p a : Prop) := v=«rabbi-shimon-b-lakish» ∧ ((a ↔ s ∨ p))

theorem criterion (s p a : Prop) (h : test «rabbi-shimon-b-lakish» s p a) :
    (a ∧ ¬s ↔ p ∧ ¬s) ∧ (¬a → ¬p) := by
  simp [test] at * <;> grind

theorem boundary (s p a : Prop) (h : test «rabbi-shimon-b-lakish» s p a) :
    test «rabbi-shimon-b-lakish» s (¬p) a ↔ s := by
  simp [test] at * <;> grind

end Talmud.PenitentsJusticeOverride
