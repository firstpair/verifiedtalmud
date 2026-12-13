import VerifiedTalmud.Catalog
/-! Megillah 13a:1. SOURCE: Rava's reading of the two
complaints introduced at 12b:20. MODEL: the pairs identify who spared
whom and the reported descendant. No counterfactual causality is assumed. -/
namespace Talmud.TwoLineages
open Catalog

def account (a king spared child : Person) :=
  a=«rava» ∧ ((king=«king-david» ∧ spared=«shimei» ∧ child=«mordekhai») ∨
           (king=«king-saul» ∧ spared=«agag» ∧ child=«haman»))

theorem byKing (k p c : Person) (h : account «rava» k p c) :
    (k=«king-david» ↔ c=«mordekhai») ∧ (k=«king-saul» ↔ c=«haman») := by
  rcases h.2 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem byAncestor (k c : Person) : account «rava» k «shimei» c ↔ k=«king-david» ∧ c=«mordekhai» := by
  have d : «shimei» ≠ «agag» := by decide
  simp [account,d]

theorem recover (k p k' p' c : Person)
    (h : account «rava» k p c) (i : account «rava» k' p' c) : k=k' ∧ p=p' := by
  have dn : «mordekhai» ≠ «haman» := by decide
  unfold account at *
  grind

theorem paired (p q : Person) :
    account «rava» «king-david» p «mordekhai» ∧ account «rava» «king-saul» q «haman» ↔ p=«shimei» ∧ q=«agag» := by
  have d : «king-david» ≠ «king-saul» := by decide
  simp [account,d,Ne.symm d]

end Talmud.TwoLineages
