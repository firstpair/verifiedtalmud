import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 29b:2. Rabbi Pappeyas permits repeated sifting and both reports allow it after a pebble or chip falls in.
MODEL: Compare the reported general permission with the restrictive view for already sifted flour.
-/
namespace Talmud.SiftingCommonException
open Catalog

def test (v : Person) (r p c : Prop) := v=«rabbi-pappeyas» ∧ (r ∨ p ∨ c)

theorem criterion (p c : Prop) :
    (test «rabbi-pappeyas» True p c ↔ test «rabbi-pappeyas» False p c) ↔ p ∨ c := by
  simp [test] at * <;> grind

theorem boundary (r c : Prop) :
    test «rabbi-pappeyas» r True c ∧ ¬test «rabbi-pappeyas» r False c ↔ ¬r ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.SiftingCommonException
