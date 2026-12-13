import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 30a:1-2. Rabbi Yirmeya invokes Rabbi Yohanan’s distinction between redemption by oneself and by others against the renewed betrothal inference.
MODEL: Model repeat consecration of the saplings as dependent on self-redemption. Treat divorce as analogous to loss of control, without deciding the broader law of future obligations.
-/
namespace Talmud.RedemptionAgencyAnalogy
open Catalog

def test (v w : Person) (s r d : Prop) := v=«rabbi-yirmeyah» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((s ↔ r) ∧ (d → ¬s))

theorem criterion (s r d : Prop) (h : test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» s r d) (q : d) :
    ¬r ∧ ¬test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» s True d := by
  simp [test,«rabbi-yirmeyah»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s r d : Prop) (h : test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» s r d) (q : ¬r) :
    test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» s r True ∧ test «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» s r False ∧ ¬s := by
  simp [test,«rabbi-yirmeyah»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RedemptionAgencyAnalogy
