import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:5:4-5. Rabbi Yirmeya raises an extension beyond inherited terumah and Rabbi Zeira questions it.
MODEL: Compare the proposed and narrower scopes, using inheritance and acquisition through another as alternative title grounds. Treat priestly business separately from title.
-/
namespace Talmud.OilEntitlementScope
open Catalog

def test (v : Person) (i a b : Prop) := b ∧ (v=«rabbi-yirmeyah» ∧ (i ∨ a) ∨ v=«rav-zera» ∧ i)

theorem criterion (i a b : Prop) :
    test «rabbi-yirmeyah» i a b ∧ ¬test «rav-zera» i a b ↔ ¬i ∧ a ∧ b := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

theorem boundary (i a b : Prop) (h : test «rabbi-yirmeyah» i a b) :
    (test «rabbi-yirmeyah» i False b ↔ test «rav-zera» i a b) ∧ ¬test «rabbi-yirmeyah» i a (¬b) := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

end Talmud.OilEntitlementScope
