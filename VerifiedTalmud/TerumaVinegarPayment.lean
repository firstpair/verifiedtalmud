import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:4:4. Rabbi adds the fifth, and Rabbi Immi reports agreement in the qualifying vinegar case.
MODEL: Treat principal and statutory addition as separate inputs without choosing a convention for calculating the fifth. The narrower rule represents the reported agreement only.
-/
namespace Talmud.TerumaVinegarPayment
open Catalog

def test (v : Person) (qualifying : Prop) (base increment total : Nat) := total=base+increment ∧ (v=«rabi» ∨ (v=«rabbi-ammi» ∧ qualifying))

theorem criterion (q : Prop) (b i t : Nat) :
    test «rabi» q b i t ∧ ¬test «rabbi-ammi» q b i t ↔ ¬q ∧ t=b+i := by
  simp [test,«rabi»,«rabbi-ammi»] at * <;> grind

theorem boundary (q : Prop) (b i t : Nat) (h : test «rabbi-ammi» q b i t) :
    test «rabi» q b i t ∧ (t>b ↔ i>0) := by
  simp [test,«rabi»,«rabbi-ammi»] at * <;> grind

end Talmud.TerumaVinegarPayment
