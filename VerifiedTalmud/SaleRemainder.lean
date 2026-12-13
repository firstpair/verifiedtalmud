import VerifiedTalmud.Catalog

namespace Talmud.SaleRemainder
open Catalog

/- SOURCE: Bava Kamma 78b:22–24.
MODELING: Rabbi Yirmeya’s reservation of the fetus. Compare counting bodily membership alone with also counting dependency. The latter is hypothetical and the question remains open. -/

def withheld (p : Person) (broad member depends : Prop) := p=«rabbi-yirmeyah» ∧ (member ∨ (broad ∧ depends))

theorem gap (m d : Prop) : withheld «rabbi-yirmeyah» True m d ∧ ¬withheld «rabbi-yirmeyah» False m d ↔ d ∧ ¬m := by
  unfold withheld at *
  grind

theorem robust (m d : Prop) : (∀ b, withheld «rabbi-yirmeyah» b m d) ↔ m := by
  constructor
  · intro h; exact (h False).2.resolve_right (by simp)
  · intro h b; exact ⟨rfl, Or.inl h⟩

end Talmud.SaleRemainder
