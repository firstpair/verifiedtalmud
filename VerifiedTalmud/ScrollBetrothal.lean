import VerifiedTalmud.Catalog

namespace Talmud.ScrollBetrothal
open Catalog

/- SOURCE: Jerusalem Nedarim 5:5:2.
MODELING: Sabbatai and Hasida brought an incident to Yose.
Keep the original scroll's ownership open and test which direction
of inference would extend the negative answer to both cases. -/

inductive Owner where | privateOwner | publicBody deriving DecidableEq

def incident (first second : Person) (o : Owner) (valid : Owner → Prop) :=
  first = «rebbi-sabbatai» ∧ second = «rebbi-hasida» ∧ ¬ valid o

theorem needBridge (a b : Owner) (v : Owner → Prop) :
    (incident «rebbi-sabbatai» «rebbi-hasida» a v →
     incident «rebbi-sabbatai» «rebbi-hasida» b v) ↔ (v b → v a) := by
  simp [incident]
  grind

theorem directionMatters (a b : Owner) :
    (∀ v, incident «rebbi-sabbatai» «rebbi-hasida» a v →
      incident «rebbi-sabbatai» «rebbi-hasida» b v) ↔ a = b := by
  constructor
  · intro k
    apply Classical.byContradiction
    intro h
    exact (k (fun x => x = b) ⟨rfl,rfl,h⟩).2.2 rfl
  · rintro rfl _
    exact id

theorem bothReadings (v : Owner → Prop) :
    (incident «rebbi-sabbatai» «rebbi-hasida» .privateOwner v ∧
     incident «rebbi-sabbatai» «rebbi-hasida» .publicBody v) ↔
      ¬ ∃ o, v o := by
  constructor
  · rintro ⟨a,b⟩ ⟨o,h⟩
    cases o
    · exact a.2.2 h
    · exact b.2.2 h
  · intro h
    exact ⟨⟨rfl,rfl,fun k => h ⟨_,k⟩⟩,⟨rfl,rfl,fun k => h ⟨_,k⟩⟩⟩

end Talmud.ScrollBetrothal
