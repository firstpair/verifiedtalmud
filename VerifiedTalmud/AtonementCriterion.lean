import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 8a:15. The answers about childbirth and the nazir invoke Shimon’s derivation from the passage itself (§§11,15–16).
MODEL: Test a sufficient exclusion of cases outside sanctuary impurity despite an assumed sin. No claim that sanctuary impurity alone suffices.
-/
namespace Talmud.AtonementCriterion
open Catalog

def permits (v : Person) (sin sanctuary included : Prop) :=
  (v=«shimon-bar-yochai» ∨ v=«rabbi-elazar-hakappar») ∧
    (included → sanctuary) ∧ sin

theorem rejection (s i : Prop)
    (h : permits «rabbi-elazar-hakappar» s False i) : ¬(s → i) := by
  exact fun f => h.2.1 (f h.2.2)

theorem sharedRestriction (s t a b : Prop)
    (h : permits «rabbi-elazar-hakappar» s False a)
    (k : permits «shimon-bar-yochai» t False b) : ¬(a ∨ b) ∧ s ∧ t := by
  exact ⟨fun w => w.elim h.2.1 k.2.1,h.2.2,k.2.2⟩

end Talmud.AtonementCriterion
