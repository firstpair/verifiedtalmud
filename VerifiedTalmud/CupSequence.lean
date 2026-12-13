import VerifiedTalmud.Catalog
/-! SOURCE Pesachim 119b:4–7. MODELING First willing recipient in Rav Avira’s account. Do not infer a rule about present practice. -/
namespace Talmud.CupSequence
open Catalog

def order := [«abraham»,«isaac»,«jacob»,«moses»,«joshua»,«king-david»]
def refuses (p : Person) := p = «abraham» ∨ p = «isaac» ∨ p = «jacob» ∨ p = «moses» ∨ p = «joshua»
theorem last (p : Person) : p ∈ order ∧ ¬ refuses p ↔ p = «king-david» := by
  have : ¬ refuses «king-david» := by unfold refuses; decide
  simp only [order,List.mem_cons,List.not_mem_nil]
  unfold refuses at *
  grind
theorem penultimate : order.Nodup ∧ order[4]? = some «joshua» ∧ order[5]? = some «king-david» := by decide
def citingChild (person child : Person) := person = «abraham» ∧ child = «ishmael» ∨ person = «isaac» ∧ child = «esau»
theorem notAll (p q : Person) (h : citingChild p q) : refuses p ∧ p ≠ «joshua» := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> unfold refuses <;> decide
theorem father (p : Person) : citingChild p «esau» ↔ p = «isaac» := by
  simp [citingChild,show «esau» ≠ «ishmael» by decide]

end Talmud.CupSequence
