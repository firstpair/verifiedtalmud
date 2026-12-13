import VerifiedTalmud.Catalog
/-! 65a:7. ATTRIBUTION Rav Ashi reconciles the reported objection with Nathan’s distinction between necessary and unnecessary rabbinically restricted acts. -/
namespace Talmud.NecessaryRabbinicAct
open Catalog

def permitted (p : Person) (necessary : Prop) := p = «rabbi-natan-habavli» ∧ necessary

theorem asymmetry (a b : Prop) :
    (permitted «rabbi-natan-habavli» a ∧ ¬permitted «rabbi-natan-habavli» b) ↔ a ∧ ¬b := by simp [permitted]

theorem noBlanket : ¬ (∀ n : Prop, permitted «rabbi-natan-habavli» n) := by
  intro h
  exact (h False).2

end Talmud.NecessaryRabbinicAct
