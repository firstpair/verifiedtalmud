import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 61b:10. Rabbi Yoḥanan treats the paternal vow as transmitted law. The Gemara denies that the proposed verse can exclude it.
MODEL: Test the exclusion argument assuming it requires a scriptural target, and that the transmitted rule here lacks such a target.
-/
namespace Talmud.UnwrittenPaternalRule
open Catalog

def test (v : Person) (transmitted written exclusion : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (transmitted → ¬written) ∧ (exclusion → written)

theorem criterion (t w e : Prop) (h : test «rabbi-yochanan-b-napacha» t w e) :
    (t → ¬e) ∧ (e → ¬t) := by
  simp [test] at * <;> grind

theorem boundary (t e : Prop) :
    (∃ w : Prop, test «rabbi-yochanan-b-napacha» t w e) ↔ ¬(t ∧ e) := by
  constructor
  · rintro ⟨w,h⟩
    exact fun k => (criterion t w e h).1 k.1 k.2
  · intro h
    exact ⟨e,by simp [test] at * <;> grind⟩

end Talmud.UnwrittenPaternalRule
