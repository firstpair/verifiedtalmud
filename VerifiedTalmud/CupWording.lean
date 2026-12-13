import VerifiedTalmud.Catalog
/-! 2:3:2. LANGUAGE Yirmeya reports Zeira’s objection to exchanging the two formulas. Test the form alone, not the sufficiency of a vow. -/
namespace Talmud.CupWording
open Catalog

inductive Form where | nazir | offering deriving DecidableEq
def barred (via source : Person) (said intended : Form) :=
  via = «rabbi-yirmeyah» ∧ source = «rav-zera» ∧
    ((said = .nazir ∧ intended = .offering) ∨ (said = .offering ∧ intended = .nazir))

theorem mismatch (a b : Form) : barred «rabbi-yirmeyah» «rav-zera» a b ↔ a ≠ b := by
  cases a <;> cases b <;> unfold barred <;> decide

theorem twice (a b c : Form) (h : barred «rabbi-yirmeyah» «rav-zera» a b) (k : barred «rabbi-yirmeyah» «rav-zera» b c) : a = c := by
  rw [mismatch] at h k
  cases a <;> cases b <;> cases c <;> simp_all

end Talmud.CupWording
