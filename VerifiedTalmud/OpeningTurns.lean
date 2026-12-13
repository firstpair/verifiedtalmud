import VerifiedTalmud.Catalog
import VerifiedTalmud.FirstConsoler
/-! Moed Katan 28b:23. MODEL: extend the one strict comparison to
an arbitrary group in the same conversation. All times are positions in
that conversation. The order among consolers is left free. -/
namespace Talmud.OpeningTurns
open Catalog

def beforeAll (speaker mourner : Person) (friends : Person → Prop) (t : Person → Nat) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ ∀ p, friends p → t mourner < t p

theorem specialize (s : Person → Prop) (t : Person → Nat) (e : s «eliphaz-(friend-of-job)»)
    (h : beforeAll «rabbi-yochanan-b-napacha» «job-of-uz» s t) : FirstConsoler.prior «rabbi-yochanan-b-napacha» t :=
  ⟨rfl,h.2 _ e⟩

theorem disjoint (s : Person → Prop) (t : Person → Nat) (h : beforeAll «rabbi-yochanan-b-napacha» «job-of-uz» s t) :
    ¬s «job-of-uz» := fun a => Nat.lt_irrefl _ (h.2 _ a)

theorem possible (s : Person → Prop) :
    (∃ t, beforeAll «rabbi-yochanan-b-napacha» «job-of-uz» s t) ↔ ¬s «job-of-uz» := by
  constructor
  · rintro ⟨t,h⟩
    exact disjoint _ _ h
  · intro h
    refine ⟨fun p => if p = «job-of-uz» then 0 else 1,rfl,?_⟩
    intro p hp
    have e : p ≠ «job-of-uz» := by rintro rfl; exact h hp
    simp [e]

theorem exampleOnly : ∃ t, FirstConsoler.prior «rabbi-yochanan-b-napacha» t ∧
    ¬beforeAll «rabbi-yochanan-b-napacha» «job-of-uz» (fun _ => True) t := by
  obtain ⟨t,h,_⟩ := FirstConsoler.flexible 0
  exact ⟨t,h,fun a => disjoint _ _ a trivial⟩

end Talmud.OpeningTurns
