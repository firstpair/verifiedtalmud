import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 70b:9-10. Rabbi treats the two mentions as one public ram. Rabbi Elazar son of Rabbi Shimon treats them as two.
MODEL: Aggregate independent years. Exclude personal offerings.
-/
namespace Talmud.RamIdentity
open Catalog

def test (v : Person) (years : Nat) := if v=«rabi» then years else 2*years

theorem mixed (a b : Nat) :
    test «rabi» a+test «rabbi-elazar-b-shimon» b=(a+b)+b := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> omega

theorem inverse (years count : Nat) :
    (∃ a b, a+b=years ∧ test «rabi» a+test «rabbi-elazar-b-shimon» b=count) ↔ years≤count ∧ count≤2*years := by
  constructor
  · rintro ⟨a,b,h,k⟩; simp [test,«rabi»,«rabbi-elazar-b-shimon»] at k; omega
  · intro h; exact ⟨2*years-count,count-years,by omega,by simp [test,«rabi»,«rabbi-elazar-b-shimon»]; omega⟩

end Talmud.RamIdentity
