import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 65b:7-8. Rabbi Yehuda HaNasi’s 365-day year allows the Gemara to question inevitable disqualification by age.
MODEL: Use elapsed days below 365 as in the English example. Other age requirements and the subsequent decree remain outside the model.
-/
namespace Talmud.SolarCarryover
open Catalog

def test (v : Person) (age interval : Nat) := v=«rabi» ∧ age+interval<365

theorem threshold (a i : Nat) :
    test «rabi» a i ↔ a<365-i := by
  simp [test] at * <;> omega

theorem ordinary (a : Nat) :
    test «rabi» a 354 ↔ a≤10 := by
  simp [test] at * <;> omega

theorem robust (a lo hi : Nat) (h : lo≤hi) :
    (∀ i, lo≤i → i≤hi → test «rabi» a i) ↔ a+hi<365 := by
  constructor
  · intro f; exact (f hi h (Nat.le_refl _)).2
  · intro k i _ p; exact ⟨rfl,by omega⟩

end Talmud.SolarCarryover
