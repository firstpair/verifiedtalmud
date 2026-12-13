import VerifiedTalmud.Catalog

namespace Talmud.BedLattice
open Catalog

/- SOURCE: Jerusalem Moed Katan 1:8:3.
MODELING: A box requires both directions. The teaching to Samuel bar Ḥanina fixes the task but leaves open whether both authorities agree. The English of paragraph 1 is displaced. Only paragraph 3 is used. -/

inductive Reading where | both | either
def meets : Reading → Nat → Nat → Prop
  | .both, w, f => w > 0 ∧ f > 0
  | .either, w, f => (w > 0 ∧ f = 0) ∨ (f > 0 ∧ w = 0)
def lesson (student : Person) (warp weft : Nat) :=
  student = «samuel-b-hanina» ∧ meets .both warp weft

theorem boxes {w f b : Nat} (bound : b ≤ w*f) (three : 3 ≤ b) :
    lesson «samuel-b-hanina» w f := by
  refine ⟨rfl, ?_⟩
  cases w <;> cases f <;> simp_all [meets] <;> omega

theorem excludesSingle (w f : Nat) (h : lesson «samuel-b-hanina» w f) :
    ¬ meets .either w f := by
  simp [lesson, meets] at *
  omega

def report (agreement : Bool) (p : Person) : Reading :=
  if p = «rabbi-yochanan-b-napacha» ∧ agreement = false then .either else .both

theorem cannotIdentify (w f : Nat) (h : lesson «samuel-b-hanina» w f) :
    meets (report true «rabbi-yochanan-b-napacha») w f ∧
    ¬ meets (report false «rabbi-yochanan-b-napacha») w f := by
  simp only [report, true_and, ↓reduceIte, Bool.true_eq_false]
  exact ⟨h.2, excludesSingle w f h⟩

end Talmud.BedLattice
