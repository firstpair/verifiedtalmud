import VerifiedTalmud.Catalog
/-! SOURCE Berakhot 13a:8–14. MODELING Test three grounds for distinguishing a reference to an earlier name. Sarah’s command is addressed to Abraham. The scriptural use of Jacob is a separate exception. -/
namespace Talmud.EarlierNames
open Catalog

def oldForm (who : Person) (w : String) :=
  who = «abraham» ∧ w = "אברם" ∨ who = «sarah» ∧ w = "שרי" ∨ who = «jacob» ∧ w = "יעקב"
def objection (p speaker : Person) (past : Prop) :=
  ¬past ∧ (p = «abraham» ∨ p = «sarah» ∧ speaker = «abraham»)
theorem restrict (s : Person) : objection «sarah» s False ↔ s = «abraham» := by
  simp [objection,show «sarah» ≠ «abraham» by decide]
theorem distinguish (s : Person) (past : Prop) (h : s ≠ «abraham») (w : String) (p : Person)
    (n : oldForm p w) : objection p s past ↔ ¬past ∧ w = "אברם" := by
  rcases n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [objection,h,show «sarah» ≠ «abraham» by decide,show «jacob» ≠ «abraham» by decide,
      show ("שרי" : String) ≠ "אברם" by decide,show ("יעקב" : String) ≠ "אברם" by decide]
theorem retrospective (s : Person) : oldForm «abraham» "אברם" ∧ ¬objection «abraham» s True ∧
    objection «abraham» s False := by simp [oldForm,objection]
theorem restored (s : Person) : oldForm «jacob» "יעקב" ∧ ¬objection «jacob» s False := by
  simp [oldForm,objection,show «jacob» ≠ «abraham» by decide,show «jacob» ≠ «sarah» by decide]

end Talmud.EarlierNames
