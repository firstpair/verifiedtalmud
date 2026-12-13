import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:5:9. The corrected report pairs Rabbi Yohanan’s permission with the earlier valuation rather than current value.
MODEL: Compare earlier and current value plus an available redemption budget. Do not resolve the identity of Kahana.
-/
namespace Talmud.ChickValuationVersions
open Catalog

def test (v : Person) (e c x : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (e≤x ∧ x<c)

theorem criterion (e c x : Nat) (h : test «rabbi-yochanan-b-napacha» e c x) :
    e<c ∧ x-e<c-e := by
  simp [test] at * <;> grind

theorem boundary (e c : Nat) :
    (∃ x, test «rabbi-yochanan-b-napacha» e c x) ↔ e<c := by
  constructor
  · rintro ⟨x,h⟩
    exact (criterion e c x h).1
  · intro h
    exact ⟨e,by simp [test,h]⟩

end Talmud.ChickValuationVersions
