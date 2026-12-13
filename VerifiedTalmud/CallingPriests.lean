import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 38a:15. Abaye reports a plural requirement. Rav Hisda reports a priestly caller.
MODEL: Compare independent filters on the same proposed call. Their conjunction is an analytical test, not a ruling settling the passage.
-/
namespace Talmud.CallingPriests
open Catalog

def passes (v : Person) (n : Nat) (priest : Prop) :=
  (v = «abaye» ∧ 2 ≤ n) ∨ (v = «rav-chisda» ∧ priest)

theorem independent :
    (∃ n p, passes «abaye» n p ∧ ¬ passes «rav-chisda» n p) ∧
    (∃ n p, passes «rav-chisda» n p ∧ ¬ passes «abaye» n p) := by
  constructor
  · exact ⟨2,False,by simp [passes, «abaye», «rav-chisda»]⟩
  · exact ⟨1,True,by simp [passes, «abaye», «rav-chisda»]⟩

theorem addOne (n : Nat) (p : Prop) :
    (¬ passes «abaye» n p ∧ passes «abaye» (n+1) p ∧ passes «rav-chisda» (n+1) p)
      ↔ n = 1 ∧ p := by
  simp [passes, «abaye», «rav-chisda»]
  grind

end Talmud.CallingPriests
