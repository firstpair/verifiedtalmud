import VerifiedTalmud.VowLanguage
import VerifiedTalmud.Catalog

namespace Talmud.LayDissolution
open Catalog VowLanguage

/- SOURCE: Nedarim 78a:1–3.
MODELING: Keep the distinction between nullification and dissolution. A panel can select three laypeople or one expert. Assign the former to Aha bar Jacob, leaving the variant attribution for the latter open. These credentials model the sage’s function only. -/

def available (p : Person) (lay expert : Nat) :=
  (p = «rav-aha-b-yaakov» ∧ 3 ≤ lay) ∨ 1 ≤ expert
def valid (p : Person) (l e : Nat) (w : Words) := available p l e ∧ authorized .sage w

theorem gap (l e : Nat) :
    (valid «rav-aha-b-yaakov» l e .dissolve ∧ e = 0) ↔ 3 ≤ l ∧ e = 0 := by
  simp [valid,available,authorized]
  <;> omega

theorem disjoint (l e : Nat) (w : Words)
    (h : valid «rav-aha-b-yaakov» l e w) : ¬authorized .husband w := by
  intro a
  have := matching_unique .sage .husband w h.2 a
  contradiction

theorem minimum (l e n : Nat) :
    (∃ k ≤ n, valid «rav-aha-b-yaakov» (l+k) e .dissolve)
    ↔ e > 0 ∨ 3-l ≤ n := by
  simp only [valid,available,authorized,eq_self,true_and,and_true]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · intro h
    exact ⟨n,Nat.le_refl _,by omega⟩

end Talmud.LayDissolution
