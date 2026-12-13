import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah  3:5:10. Borqai's report and the reply about David and Gad.
MODELING: the objection extends exclusion for sacred use to a site of
worship. Ordinary selection is blocked there. A prophetic direction
is a separate ground, without deciding whether it changes site status.
-/
namespace Talmud.MountainWorship
open Catalog

variable {Site : Type}

def report (teacher : Person) (hill used : Site → Prop) :=
  teacher = «rebbi-borqai» ∧ ∀ s, hill s → used s

def selection (hill used directed : Site → Prop) (s : Site) :=
  hill s ∧ (¬used s ∨ directed s)

theorem needsDirection (h u d : Site → Prop) (r : report «rebbi-borqai» h u) :
    (∃ x, selection h u d x) ↔ ∃ x, h x ∧ d x := by
  unfold selection
  grind [report]

theorem ordinaryCounterexample (h u : Site → Prop) :
    (¬report «rebbi-borqai» h u) ↔ ∃ x, selection h u (fun _ => False) x := by
  simp [report, selection]

def ascent (who prophet : Person) (d : Site → Prop) (s : Site) :=
  who = «king-david» ∧ prophet = «gad-the-seer» ∧ d s

theorem uniqueSite (h u d : Site → Prop) (s : Site)
    (r : report «rebbi-borqai» h u) (hill : h s)
    (word : ascent «king-david» «gad-the-seer» d s) :
    (∀ x, selection h u d x ↔ x = s) ↔ ∀ x, h x → d x → x = s := by
  unfold selection
  grind [report, ascent]

end Talmud.MountainWorship
