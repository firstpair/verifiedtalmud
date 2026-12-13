import VerifiedTalmud.Catalog
/-! 47b:19. SOURCE report from the school of Karna. DISPUTE whose liability is at issue, continuing at 47b:20. Both readings conditional, no choice of final ruling. -/
namespace Talmud.ForeignOxReading
open Catalog

inductive Party where
  | yard
  | ox
  deriving DecidableEq

def verdict (reporter : Person) (subject : Party) (consent : Prop) (liable : Party → Prop) :=
  reporter = «rebbi-yehudah-b-rebbi-simon» ∧ (liable subject ↔ consent)

theorem commonVerdict (c : Prop) (f : Party → Prop) :
    verdict «rebbi-yehudah-b-rebbi-simon» .yard c f ∧ verdict «rebbi-yehudah-b-rebbi-simon» .ox c f ↔ ∀ p, f p ↔ c := by
  constructor
  · rintro ⟨a,b⟩ p
    cases p
    · exact a.2
    · exact b.2
  · exact fun h => ⟨⟨rfl,h _⟩,⟨rfl,h _⟩⟩

theorem ambiguous (c : Prop) (a : Party) :
    ∃ f g : Party → Prop, verdict «rebbi-yehudah-b-rebbi-simon» a c f ∧ verdict «rebbi-yehudah-b-rebbi-simon» a c g ∧ f ≠ g := by
  refine ⟨fun _ => c, fun p => if p = a then c else ¬ c, ⟨rfl,Iff.rfl⟩, ⟨rfl,by simp⟩, ?_⟩
  intro e
  cases a with
  | yard => have h := congrFun e .ox; simp at h
  | ox => have h := congrFun e .yard; simp at h

end Talmud.ForeignOxReading
