import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 144a:7-8. Rabbi Yirmeya invokes paternal storage, while Rav Pappi and Rav Yehuda cite even a pot of fish.
MODEL: Compare sufficient evidence of reservation from the two cited indicators. Failure to show reservation is not proof of a gift.
-/
namespace Talmud.NuptialReservation
open Catalog

def test (v : Person) (storage pot : Prop) := storage ∨ (v=«rav-pappi» ∧ pot)

theorem separate (s p : Prop) :
    (test «rav-pappi» s p ∧ ¬test «rabbi-yirmeyah» s p) ↔ p ∧ ¬s := by
  simp [test,«rabbi-yirmeyah»,«rav-pappi»] at * <;> grind

theorem combine (a b p q : Prop) :
    (test «rav-pappi» (a ∨ b) (p ∨ q) ∧ ¬test «rabbi-yirmeyah» (a ∨ b) (p ∨ q)) ↔ ¬a ∧ ¬b ∧ (p ∨ q) := by
  simp [test,«rabbi-yirmeyah»,«rav-pappi»] at * <;> grind

end Talmud.NuptialReservation
