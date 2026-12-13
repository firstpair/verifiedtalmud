import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 45b:3-5. Rabbi Akiva and Ben Nannas reverse the dependence between loaves and lambs. Rabbi Shimon accepts the latter result while disputing its reason.
MODEL: Test whether the available components can proceed, assuming at least one kind present. No claim that a shared decision determines a rationale.
-/
namespace Talmud.AccompanimentDirection
open Catalog

def test (v : Person) (bread sheep : Prop) := (v=«rabbi-akiva» ∧ bread) ∨ ((v=«rabbi-shimon-b-nannas» ∨ v=«shimon-bar-yochai») ∧ sheep)

theorem opposites (b s : Prop) :
    (test «rabbi-akiva» b s ↔ test «rabbi-shimon-b-nannas» b s) ↔ (b ↔ s) := by
  simp [test,«rabbi-akiva»,«rabbi-shimon-b-nannas»,«shimon-bar-yochai»] at * <;> grind

theorem independence (b s : Prop) :
    (test «shimon-bar-yochai» b s ↔ test «rabbi-shimon-b-nannas» b s) ∧ ((test «shimon-bar-yochai» b s ∧ ¬test «rabbi-akiva» b s) ↔ s ∧ ¬b) := by
  simp [test,«rabbi-akiva»,«rabbi-shimon-b-nannas»,«shimon-bar-yochai»] at * <;> grind

end Talmud.AccompanimentDirection
