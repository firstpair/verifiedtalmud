import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:1:13. Levi reports Resh Lakish’s explanation of shared location as preventing public identification of the transgressor.
MODEL: Compare locations alone for burnt and sin offerings. Assume the observer knows the two candidate sites but has no other signal.
-/
namespace Talmud.OfferingPrivacyInference
open Catalog

def test (v : Person) (authority : Person) (burnt sin observed : Nat) := v=«rabbi-levi» ∧ authority=«rabbi-shimon-b-lakish» ∧ (observed=burnt ∨ observed=sin)

theorem criterion (b s : Nat) :
    (∀ o, test «rabbi-levi» «rabbi-shimon-b-lakish» b s o → o=b ∧ o=s) ↔ b=s := by
  constructor
  · intro h
    exact (h b (by simp [test])).2
  · intro h o
    simp [test,h]

theorem boundary (b s : Nat) :
    (∃ o, test «rabbi-levi» «rabbi-shimon-b-lakish» b s o ∧ o≠b) ↔ b≠s := by
  constructor
  · rintro ⟨o,h,k⟩
    simp [test] at h <;> grind
  · intro h
    exact ⟨s,by simp [test],Ne.symm h⟩

end Talmud.OfferingPrivacyInference
