import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:9:2. Rav Abba bar Ilay transmits Rav’s image of lips tiring from repeated declarations of enough.
MODEL: An illustrative finite speaking capacity and count of unvoiced acknowledgments distinguish exhaustion of speech from exhaustion of blessing. These are not ritual quotas.
-/
namespace Talmud.EnoughBlessing
open Catalog

def test (v : Person) (blessings capacity spoken pending : Nat) := v=«rav-abba-b-ilay» ∧ spoken=min blessings capacity ∧ spoken+pending=blessings

theorem criterion (b c s p : Nat) (h : test «rav-abba-b-ilay» b c s p) :
    0<p ↔ c<b ∧ s=c := by
  simp [test] at * <;> grind

theorem boundary (b c s p k : Nat) (h : test «rav-abba-b-ilay» b c s p) (hp : 0<p) :
    test «rav-abba-b-ilay» (b+k) c s (p+k) := by
  simp [test] at * <;> grind

end Talmud.EnoughBlessing
