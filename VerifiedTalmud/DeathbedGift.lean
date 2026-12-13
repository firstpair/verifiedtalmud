import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 67b:15-16. Mar Ukva’s final half is contrasted with Usha’s lifetime fifth. The Gemara exempts a deathbed disposition.
MODEL: Use exact integral shares and compare the same remaining wealth without treating earlier donations as part of it.
-/
namespace Talmud.DeathbedGift
open Catalog

def test (v : Person) (estate gift : Nat) := v=«mar-ukva» ∧ estate=2*gift

theorem incompatible (e g : Nat) (h : test «mar-ukva» e g) :
    5*g≤e ↔ e=0 := by
  simp [test] at * <;> omega

theorem excess (e g n : Nat) (h : test «mar-ukva» e g) (k : 5*n=e) :
    10*(g-n)=3*e := by
  simp [test] at * <;> omega

end Talmud.DeathbedGift
