import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 100a:9. Two proposed ways to distinguish Yosef's case
from the nazirite baraita. The latter's opening clause constrains its
attribution in 100a:10.
MODEL: compare only the two explanations advanced here. The actual
time of death is not reported in the incident.
-/
namespace Talmud.MiddayAttribution
open Catalog

def proposed (subject : Person) (firstEarly secondEarly : Prop) (secondTeacher : Person) :=
  subject = «joseph-the-priest» ∧ ¬secondEarly ∧
  (firstEarly ∨ secondTeacher = «rabbi-yishmael-b-elisha»)

def oneBaraita (opening rest : Person) := opening = rest

theorem afterMidday (v : Person) :
    proposed «joseph-the-priest» False False v ↔ v = «rabbi-yishmael-b-elisha» := by
  simp [proposed]

theorem resolved (x y : Prop) (v : Person) (a : oneBaraita «rabbi-akiva» v) :
    proposed «joseph-the-priest» x y v ↔ x ∧ ¬y := by
  unfold oneBaraita at a
  rw [←a]
  simp [proposed,«rabbi-akiva»,«rabbi-yishmael-b-elisha»]
  grind

theorem incompleteEvidence :
    (∃ t, proposed «joseph-the-priest» True False t) ∧
    (∃ t, proposed «joseph-the-priest» False False t) := by
  exact ⟨⟨«rabbi-akiva»,by simp [proposed]⟩,⟨«rabbi-yishmael-b-elisha»,by simp [proposed]⟩⟩

end Talmud.MiddayAttribution
