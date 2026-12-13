import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 6a:14-15. Rabbi Zeira distinguishes buying ingredients to prepare a mixture from buying the prepared mixture.
MODEL: Track the assessed ingredient purchases alone and assume disjoint equal units. No extension to all mixtures.
-/
namespace Talmud.DemaiMixtures
open Catalog

def test (v : Person) (raw finished due : Nat) := v=«rav-zera» ∧ due+finished=raw+finished

theorem excluded (r f d : Nat) (h : test «rav-zera» r f d) :
    r+f-d=f ∧ (r+f=d ↔ f=0) := by
  simp [test] at * <;> omega

theorem merge (r f d s g e : Nat) (h : test «rav-zera» r f d) (k : test «rav-zera» s g e) :
    test «rav-zera» (r+s) (f+g) (d+e) := by
  simp [test] at * <;> omega

end Talmud.DemaiMixtures
