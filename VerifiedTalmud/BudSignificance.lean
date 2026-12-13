import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Maasrot 1:1:1,8. DISPUTE Yose locates the difference in what counts as food. MODELING The remaining eligibility conditions are shared. -/
namespace Talmud.BudSignificance
open Catalog

def due (kept grows food : Prop) := kept ∧ grows ∧ food
def buds (p : Person) (g sages : Prop) := p = «rabban-gamliel» ∧ g ∧ ¬ sages
theorem difference (k e g s : Prop) (h : buds «rabban-gamliel» g s) :
    (due k e g ∧ ¬due k e s) ↔ k ∧ e := by
  simp [due,h.2.1,h.2.2]
theorem indistinguishable (k e g s : Prop) (h : buds «rabban-gamliel» g s) :
    (due k e g ↔ due k e s) ↔ ¬(k ∧ e) := by
  simp [due,h.2.1,h.2.2]
theorem leavesOpen (g s : Prop) (h : buds «rabban-gamliel» g s) :
    ∃ greens : Prop, due True True g ∧ ¬ due True True greens :=
  ⟨False,⟨trivial,trivial,h.2.1⟩,fun d => d.2.2⟩

end Talmud.BudSignificance
