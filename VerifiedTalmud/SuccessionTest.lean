import VerifiedTalmud.Catalog
/-! 103b:5–8. Model only the proposed obstacle to the firstborn’s appointment. The two dimensions of succession are independent. The passage does not evaluate Shimon’s fear of sin. -/
namespace Talmud.SuccessionTest
open Catalog

def answer (son : Person) (wisdom fear : Prop) :=
  son = «rabban-gamliel-b-rabbi-(iii)» ∧ ¬ wisdom ∧ fear
def directive (sage president : Person) := sage = «rabbi-shimon-b-rabbi» ∧ president = «rabban-gamliel-b-rabbi-(iii)»
theorem compatible (s p : Person) (h : directive s p) : answer p False True ∧ s ≠ p := by
  rcases h with ⟨rfl,rfl⟩
  exact ⟨⟨rfl,id,trivial⟩, by decide⟩
theorem necessary (s p : Person) (h : directive s p) (w f : Prop) (a : answer p w f) :
    ¬answer s w f ∧ ¬(w ↔ f) := by
  exact ⟨fun b => (compatible _ _ h).2 (b.1.trans a.1.symm),fun e => a.2.1 (e.mpr a.2.2)⟩

end Talmud.SuccessionTest
