import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 112b:3-4. The Gemara explains Rav Naḥman’s mixed case by the fish finishing first while the birds continue.
MODEL: Use ordered finish times with simultaneous starts in a perforated vessel. Formalize the temporal explanation only.
-/
namespace Talmud.DischargeOrder
open Catalog

def test (v : Person) (fish birds : Nat) := v=«rav-nachman-b-yaakov» ∧ fish<birds

theorem shift (f b k : Nat)  :
    ¬test «rav-nachman-b-yaakov» (f+k) b ↔ b-f≤k := by
  simp [test] at * <;> omega

theorem uncertainty (f b c : Nat) :
    test «rav-nachman-b-yaakov» f (min b c) ↔ test «rav-nachman-b-yaakov» f b ∧ test «rav-nachman-b-yaakov» f c := by
  simp [test] at * <;> omega

end Talmud.DischargeOrder
