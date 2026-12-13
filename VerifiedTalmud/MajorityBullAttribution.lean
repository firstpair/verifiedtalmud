import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 3a:2. The Gemara excludes Rabbi Yehuda by distinguishing tribal offerings from an offering by the court.
MODEL: Use the explicit seven-tribe comparison, one bull per tribe, and no contribution by the court. Contrast a single court bull.
-/
namespace Talmud.MajorityBullAttribution
open Catalog

def test (v : Person) (t c b : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (t=7 ∧ c=0 ∧ b=t+c)

theorem criterion (t c b : Nat) (q : test «rabbi-yehudah-b-ilai» t c b) :
    b-1=6 ∧ b>c+1 := by
  simp [test] at * <;> grind

theorem boundary (t c b : Nat) (q : test «rabbi-yehudah-b-ilai» t c b) (x : Nat) :
    t+x=b ↔ x=c := by
  simp [test] at * <;> grind

end Talmud.MajorityBullAttribution
