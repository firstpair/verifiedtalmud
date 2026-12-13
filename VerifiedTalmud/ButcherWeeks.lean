import VerifiedTalmud.Catalog

namespace Talmud.ButcherWeeks
open Catalog
set_option autoImplicit false

/-! Weeks are counted from zero as completed weeks. Two and three
are alternative windows, not an attribution of either cutoff to a sage.
Tavla's request is modeled only within the requested grace period. -/
def window (w : Nat) := w = 2 ∨ w = 3
def allows (p : Person) (shop : Prop) (elapsed w : Nat) :=
  elapsed < w ∧ (p = «rabbi-tavla» ∨ (p = «rav-nachman-b-yaakov» ∧ ¬ shop))

theorem conflict (shop : Prop) (n w : Nat) :
    (allows «rabbi-tavla» shop n w ∧ ¬allows «rav-nachman-b-yaakov» shop n w)
      ↔ shop ∧ n < w := by
  simp [allows,show «rav-nachman-b-yaakov» ≠ «rabbi-tavla» by decide]
  grind

theorem robust (shop : Prop) (n : Nat) :
    (∀ w, window w → allows «rav-nachman-b-yaakov» shop n w) ↔ ¬shop ∧ n < 2 := by
  simp [window,allows,show «rav-nachman-b-yaakov» ≠ «rabbi-tavla» by decide]
  grind

theorem uncertain_week (shop : Prop) (n : Nat) :
    (∃ a b, window a ∧ window b ∧ allows «rav-nachman-b-yaakov» shop n a ∧
      ¬ allows «rav-nachman-b-yaakov» shop n b) ↔ ¬shop ∧ n = 2 := by
  simp [window,allows,show «rav-nachman-b-yaakov» ≠ «rabbi-tavla» by decide]
  grind

theorem infer_shop (shop : Prop) (n w : Nat) (h : n < 2) (k : window w) :
    ¬allows «rav-nachman-b-yaakov» shop n w ↔ shop := by
  simp [allows,show «rav-nachman-b-yaakov» ≠ «rabbi-tavla» by decide]
  unfold window at k
  grind

end Talmud.ButcherWeeks
