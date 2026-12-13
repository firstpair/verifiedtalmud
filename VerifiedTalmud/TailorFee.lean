import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 45b:8-9. Rava cites a two-dinar claim against a one-dinar admission.
MODEL: Hold owner rebuttal absent. Compare routes to the disputed dinar with and without the artisan’s oath, excluding independent proof.
-/
namespace Talmud.TailorFee
open Catalog

def test (v : Person) (retained timely sworn : Prop) := v=«rava» ∧ (retained ∨ timely ∧ sworn)

theorem oathMatters (r t : Prop) :
    (test «rava» r t True ∧ ¬test «rava» r t False) ↔ ¬r ∧ t := by
  simp [test] at * <;> grind

theorem stable (r t : Prop) :
    (∀ s : Prop, test «rava» r t s ↔ test «rava» r False s) ↔ r ∨ ¬t := by
  constructor
  · intro h; have k:=h True; simp [test] at k; grind
  · intro h s; simp [test]; grind

end Talmud.TailorFee
