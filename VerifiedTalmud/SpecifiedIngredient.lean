import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 52a:2-3. The Rabbis explain Rabbi Tarfon’s egg case by reference to specified meat and transferred flavor. The wine case parallels it.
MODEL: Track only the qualified mixture prohibition, not a rule about all broth.
-/
namespace Talmud.SpecifiedIngredient
open Catalog

def test (v : Person) (specified flavor : Prop) := v=«rabbi-tarfon» ∧ specified ∧ flavor

theorem taste (s : Prop) :
    (test «rabbi-tarfon» s True ∧ ¬test «rabbi-tarfon» s False) ↔ s := by
  simp [test] at * <;> grind

theorem recover (s f : Prop) (h : f) :
    ¬test «rabbi-tarfon» s f ↔ ¬s := by
  simp [test] at * <;> grind

end Talmud.SpecifiedIngredient
