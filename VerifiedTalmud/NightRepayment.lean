import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 65a:15. Rav Aḥa bar Yaakov made up daytime study at night.
MODEL: Use divisible time slots and a fixed personal target. Test whether a night reserve suffices, without treating this as a universal obligation.
-/
namespace Talmud.NightRepayment
open Catalog

def test (v : Person) (target day night : Nat) := v=«rav-aha-b-yaakov» ∧ target-day≤night

theorem minimum (t d n : Nat) (k : d≤t) :
    (test «rav-aha-b-yaakov» t d n ∧ (∀ m, test «rav-aha-b-yaakov» t d m → n≤m)) ↔ d+n=t := by
  constructor
  · rintro ⟨h,p⟩; have e:=p (t-d) ⟨rfl,Nat.le_refl _⟩; unfold test at h; omega
  · intro h; refine ⟨⟨rfl,by omega⟩,?_⟩; intro m p; unfold test at p; omega

theorem trade (t d n k : Nat) (h : k≤d) :
    test «rav-aha-b-yaakov» t (d-k) (n+k) ↔ test «rav-aha-b-yaakov» t d n := by
  simp [test] at * <;> omega

end Talmud.NightRepayment
