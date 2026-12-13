import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:3:5-6. Rabbi Yonah challenges an exemption for early second tithe on the view that it already counts as property.
MODEL: Model the conditional ownership argument and the reported early exemption as competing premises. Let o denote ownership, h liability and e applicability of the exemption.
-/
namespace Talmud.TitheOwnershipChallenge
open Catalog

def test (v : Person) (o h e : Prop) := v=«rabbi-yonah» ∧ ((o → h) ∧ (e → ¬h))

theorem criterion (o e : Prop) :
    test «rabbi-yonah» o True e ∨ test «rabbi-yonah» o False e ↔ ¬(o ∧ e) := by
  simp [test] at * <;> grind

theorem boundary (o e : Prop) :
    test «rabbi-yonah» o True e ∧ test «rabbi-yonah» o False e ↔ ¬o ∧ ¬e := by
  simp [test] at * <;> grind

end Talmud.TitheOwnershipChallenge
