import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 53b:7. Rabban Shimon ben Gamliel assigns baked wheat to the singular and chewing to the plural. The combined vow covers both.
MODEL: Use independent flags for the two expressions and a baked-versus-chewed flag.
-/
namespace Talmud.WheatForms
open Catalog

def test (v : Person) (singular plural baked : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (singular ∧ baked ∨ plural ∧ ¬baked)

theorem both (s p : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» s p True ∧ test «rabban-shimon-b-gamliel-(ii)» s p False) ↔ s ∧ p := by
  simp [test] at * <;> grind

theorem identify (s p a b : Prop) (h : test «rabban-shimon-b-gamliel-(ii)» s p True ↔ test «rabban-shimon-b-gamliel-(ii)» a b True) (k : test «rabban-shimon-b-gamliel-(ii)» s p False ↔ test «rabban-shimon-b-gamliel-(ii)» a b False) :
    (s ↔ a) ∧ (p ↔ b) := by
  simp [test] at * <;> grind

end Talmud.WheatForms
