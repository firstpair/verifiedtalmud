import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:6:9. Abbahu answers the challenge from the exclusion until exit by specifying entry in the usual manner.
MODEL: Model the cited exclusion for the beings in the question as a half-open interval. Silence outside that interval grants no permission.
-/
namespace Talmud.OrdinarySanctuaryInterval
open Catalog

def test (v : Person) (ordinary : Prop) (enter leave now : Nat) := v=«rabbi-abahu» ∧ ordinary ∧ enter≤now ∧ now<leave

theorem criterion (o : Prop) (e l : Nat) :
    (∃ n, test «rabbi-abahu» o e l n) ↔ o ∧ e<l := by
  constructor
  · rintro ⟨n,h⟩
    simp [test] at * <;> grind
  · rintro ⟨h,k⟩
    exact ⟨e, by simp [test,h,k]⟩

theorem boundary (o : Prop) (e l n k : Nat) (_h : test «rabbi-abahu» o e l n) :
    ¬test «rabbi-abahu» o e l (n+k) ↔ l-n≤k := by
  simp [test] at * <;> grind

end Talmud.OrdinarySanctuaryInterval
