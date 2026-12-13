import VerifiedTalmud.Catalog

namespace Talmud.ChangedMeans
open Catalog

/- SOURCE: Jerusalem Nedarim 9:2:1–2.
MODELING: Only the offered ground is tested. In the narrative the loss of property replaces literal death. The episode does not decide the historical identification or whether poverty was foreseeable. -/

def opening (teacher : Person) (change regret : Prop) :=
  teacher = Person.eliezer ∧ change ∧ regret

def episode (source subject group : Person) (dead poor : Prop) :=
  source = «rabbi-yehoshua-b-levi» ∧ subject = «moses» ∧
  group = «datan-and-aviram» ∧ ¬dead ∧ poor

theorem changedGround {dead poor regret : Prop}
    (h : episode «rabbi-yehoshua-b-levi» «moses» «datan-and-aviram» dead poor) :
    (opening Person.eliezer poor regret ↔ regret) ∧ ¬ opening Person.eliezer dead regret := by
  rcases h with ⟨_,_,_,hd,hp⟩
  simp [opening,hp,hd]

theorem stillConditional {dead poor : Prop}
    (h : episode «rabbi-yehoshua-b-levi» «moses» «datan-and-aviram» dead poor) :
    opening Person.eliezer poor True ∧ ¬ opening Person.eliezer poor False := by
  exact ⟨(changedGround h).1.mpr trivial, fun x => x.2.2⟩

theorem noChange (regret : Prop) : ¬ opening Person.eliezer False regret := by
  exact fun h => h.2.1

end Talmud.ChangedMeans
