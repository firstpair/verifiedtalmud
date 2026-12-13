import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:1:10. Rabbi Simon reports Rabbi Joshua ben Levi’s requirement to mention Hanukkah in the Sabbath additional service.
MODEL: Within the example Sabbath supplies Musaf and Hanukkah supplies the mention. Compare the rejected requirement that Hanukkah itself generate Musaf. No general calendar rule.
-/
namespace Talmud.ConcurrentDayMention
open Catalog

def test (v w : Person) (s h g : Prop) := v=«rabbi-simon» ∧ w=«rabbi-yehoshua-b-levi» ∧ (h ∧ (s ∨ g))

theorem criterion (s h g : Prop) :
    test «rabbi-simon» «rabbi-yehoshua-b-levi» s h g ∧ ¬test «rabbi-simon» «rabbi-yehoshua-b-levi» False h g ↔ s ∧ h ∧ ¬g := by
  simp [test,«rabbi-simon»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (s h g : Prop) (q : test «rabbi-simon» «rabbi-yehoshua-b-levi» s h g) :
    ¬test «rabbi-simon» «rabbi-yehoshua-b-levi» s h False ↔ ¬s ∧ g := by
  simp [test,«rabbi-simon»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.ConcurrentDayMention
