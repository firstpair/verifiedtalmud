import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:1:3. Resh Lakish includes gifts between fellows in the tithing requirement on these usually untithed goods.
MODEL: Contrast a suspicion-only account with the customary-shipment account. Assume the sender’s trusted status removes suspicion and the receiver is a fellow.
-/
namespace Talmud.TrustedGiftTithes
open Catalog

def test (v : Person) (t s u : Prop) := v=«rabbi-shimon-b-lakish» ∧ ((t → ¬s) ∧ (s ∨ u))

theorem criterion (t s u : Prop) (q : test «rabbi-shimon-b-lakish» t s u) (h : t) :
    u ∧ ¬test «rabbi-shimon-b-lakish» t s False := by
  simp [test] at * <;> grind

theorem boundary (s u : Prop) :
    test «rabbi-shimon-b-lakish» False s u ∧ ¬test «rabbi-shimon-b-lakish» True s u ↔ s := by
  simp [test] at * <;> grind

end Talmud.TrustedGiftTithes
