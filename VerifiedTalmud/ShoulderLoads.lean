import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 3:7:1. Meir uses the inability to lift with one hand. Yose refers to carrying two or three on the shoulder.
MODEL: Compare identical stones and symbolic capacities. Interpret the latter as allowing a pair or triple, without asserting a maximum of three.
-/
namespace Talmud.ShoulderLoads
open Catalog

def qualifies (v : Person) (weight hand shoulder : Nat) :=
  if v = «rabbi-meir» then hand < weight
  else 2*weight ≤ shoulder ∨ 3*weight ≤ shoulder

theorem both (w h s : Nat) :
    (qualifies «rabbi-meir» w h s ∧ qualifies «rabbi-yose-b-chalafta» w h s) ↔
      h < w ∧ 2*w ≤ s := by
  simp [qualifies, «rabbi-meir», «rabbi-yose-b-chalafta»]
  omega

theorem overlap (h s : Nat) :
    (∃ w, qualifies «rabbi-meir» w h s ∧ qualifies «rabbi-yose-b-chalafta» w h s) ↔
      2*(h+1) ≤ s := by
  simp only [both]
  constructor
  · rintro ⟨w,p,q⟩; omega
  · intro h; exact ⟨_,Nat.lt_succ_self _,h⟩

theorem opposite (h s : Nat) (a : 1 ≤ h) (b : 2 ≤ s) :
    (∃ w, 0 < w ∧ qualifies «rabbi-yose-b-chalafta» w h s ∧ ¬ qualifies «rabbi-meir» w h s) ∧
    (∃ w, 0 < w ∧ qualifies «rabbi-meir» w h s ∧ ¬ qualifies «rabbi-yose-b-chalafta» w h s) := by
  refine ⟨⟨1,?_⟩,⟨h+s+1,?_⟩⟩ <;> simp [qualifies, «rabbi-meir», «rabbi-yose-b-chalafta»] <;> omega

end Talmud.ShoulderLoads
