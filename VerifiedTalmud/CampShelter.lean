import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim  3:2:1–3. Pilgrims stay in the square. Halaphta cites tent impurity
against lodging in the synagogue.
MODELING: a common covering transmits only the hazard considered here.
Rooms and potential sources are arbitrary. Safety is tested against
possible sources, not an assertion that any building had a corpse.
-/
namespace Talmud.CampShelter
open Catalog

variable {α : Type}

def passes (teacher : Person) (roof hazard : α → Prop) :=
  teacher = «rebbi-halaphta-b-shal» ∧ ¬∃ x, roof x ∧ hazard x

theorem pooled (roof a b : α → Prop) :
    passes «rebbi-halaphta-b-shal» roof (fun x => a x ∨ b x) ↔
      passes «rebbi-halaphta-b-shal» roof a ∧ passes «rebbi-halaphta-b-shal» roof b := by
  unfold passes
  grind

theorem robust (roof : α → Prop) :
    (∀ h, passes «rebbi-halaphta-b-shal» roof h) ↔ ∀ x, ¬roof x := by
  constructor
  · exact fun h x r => (h (fun _ => True)).2 ⟨x,r,trivial⟩
  · exact fun n _ => ⟨rfl, fun ⟨x,r,_⟩ => n x r⟩

theorem comparison (a b : α → Prop) :
    (∀ h, passes «rebbi-halaphta-b-shal» b h → passes «rebbi-halaphta-b-shal» a h) ↔
      ∀ x, a x → b x := by
  constructor
  · intro all x ax
    apply Classical.byContradiction
    intro absent
    have clear : passes «rebbi-halaphta-b-shal» b (· = x) :=
      ⟨rfl,fun ⟨_,bk,e⟩ => absent (e ▸ bk)⟩
    exact (all _ clear).2 ⟨x,ax,rfl⟩
  · exact fun sub _ h => ⟨rfl,fun ⟨x,ax,r⟩ => h.2 ⟨x,sub x ax,r⟩⟩

end Talmud.CampShelter
