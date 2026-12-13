import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 88b:9-11. Rabbi Yirmeya bar Abba uses the purchaser’s title under Resh Lakish to distinguish usufruct from ownership.
MODEL: In the stated death order the purchaser must rely on the son’s present title. Full ownership by the father excludes that title. Do not extend to the later marital case.
-/
namespace Talmud.FruitOwnershipCounterfactual
open Catalog

def test (v w : Person) (f s o : Prop) := v=«rav-yirmeyah-b-abba» ∧ w=«rabbi-shimon-b-lakish» ∧ ((f → ¬s) ∧ (o → s))

theorem criterion (f s : Prop) (h : test «rav-yirmeyah-b-abba» «rabbi-shimon-b-lakish» f s True) :
    ¬f ∧ s ∧ ¬test «rav-yirmeyah-b-abba» «rabbi-shimon-b-lakish» True s False := by
  simp [test,«rav-yirmeyah-b-abba»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (f o : Prop) :
    test «rav-yirmeyah-b-abba» «rabbi-shimon-b-lakish» f True o ∨ test «rav-yirmeyah-b-abba» «rabbi-shimon-b-lakish» f False o ↔ ¬(f ∧ o) := by
  simp [test,«rav-yirmeyah-b-abba»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.FruitOwnershipCounterfactual
