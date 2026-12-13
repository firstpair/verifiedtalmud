import VerifiedTalmud.Catalog

namespace Talmud.BasketAttribution
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 3:4:9–10.
MODELING: Two speakers, two remarks. Abstract the proposed link from the silver-bowl question to the vessel remark as a conditional premise, not a fact of grammar. -/

def split (a b : Person) (vessel vegetables : Person) :=
  (vessel = a ∧ vegetables = b) ∨ (vessel = b ∧ vegetables = a)

theorem identifies (v g : Person)
    (s : split «rabbi-yonah» «rabbi-yirmeyah» v g) :
    v = «rabbi-yonah» ↔ g = «rabbi-yirmeyah» := by
  have ne : «rabbi-yonah» ≠ «rabbi-yirmeyah» := by decide
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ne,Ne.symm ne]

theorem dependsOnLink (asks : Prop) :
    (∀ v g, split «rabbi-yonah» «rabbi-yirmeyah» v g →
      (asks → v = «rabbi-yonah») → g = «rabbi-yirmeyah») ↔ asks := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    exact (by decide : «rabbi-yonah» ≠ «rabbi-yirmeyah»)
      (h _ _ (Or.inr ⟨rfl,rfl⟩) (fun a => (k a).elim))
  · intro a v g h k
    exact (identifies v g h).mp (k a)

end Talmud.BasketAttribution
