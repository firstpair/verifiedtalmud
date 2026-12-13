import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 1:4:1. Rabban Shimon ben Gamliel sets the ox-and-equipment test for the three owners' trees.
MODEL: For three trees along a line, require passage through both successive gaps. Width includes the harness. Ignore independent upper bounds.
-/
namespace Talmud.OrchardPassages
open Catalog

def passable (v : Person) (w x y : Nat) :=
  v = «rabban-shimon-b-gamliel-(ii)» ∧ w ≤ x ∧ w ≤ y

theorem allocate (w total : Nat) :
    (∃ x y, x+y = total ∧ passable «rabban-shimon-b-gamliel-(ii)» w x y) ↔
    2*w ≤ total := by
  simp only [passable, eq_self, true_and]
  constructor
  · rintro ⟨x,y,h⟩
    omega
  · exact fun h => ⟨w,total-w,by omega⟩

theorem tight (w x y : Nat) (h : passable «rabban-shimon-b-gamliel-(ii)» w x y)
    (t : x+y = 2*w) : x = w ∧ y = w := by
  unfold passable at h
  omega

theorem totalNotEnough (w : Nat) (h : 0 < w) :
    ¬ passable «rabban-shimon-b-gamliel-(ii)» w (w-1) (w+1) := by
  simp [passable]
  omega

end Talmud.OrchardPassages
