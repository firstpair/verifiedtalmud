import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 132a:10. Rabbi Eliezer’s exemption is contrasted with Rav Huna bar Hiyya’s explanation of the Sages’ half liability.
MODEL: Represent the full gift by two equal integral shares. Model collection in the absence of the requested proof about paternal descent.
-/
namespace Talmud.HalfGiftHybrid
open Catalog

def test (v : Person) (h r : Nat) := (v=«rabbi-eliezer-b-hyrcanus» ∧ r=0) ∨ (v=«rav-huna-b-chiya» ∧ r=h)

theorem criterion (h r : Nat) :
    (test «rabbi-eliezer-b-hyrcanus» h r ∧ test «rav-huna-b-chiya» h r) ↔ h=0 ∧ r=0 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rav-huna-b-chiya»] at * <;> grind

theorem boundary (h r k : Nat) (q : test «rav-huna-b-chiya» h r) (p : 0<h) :
    r<2*h ∧ (r+k=2*h ↔ k=r) ∧ ¬test «rabbi-eliezer-b-hyrcanus» h r := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rav-huna-b-chiya»] at * <;> grind

end Talmud.HalfGiftHybrid
