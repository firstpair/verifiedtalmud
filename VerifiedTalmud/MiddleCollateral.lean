import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 9:12:2. Simai explains the court officer’s intermediate choice by contrasting two interested choices.
MODEL: Ordered grades of value. No presumption of equally spaced grades.
-/
namespace Talmud.MiddleCollateral
open Catalog

def choice (v : Person) (lo mid hi : Nat) :=
  v=«rebbi-simai» ∧ lo≤mid ∧ mid≤hi

theorem minimax (l m h : Nat) (a : choice «rebbi-simai» l m h) :
    max (m-l) (h-m) < h-l ↔ l<m ∧ m<h := by
  simp [choice] at a; omega

theorem tight (l h : Nat) (a : l≤h) :
    (∃ m, choice «rebbi-simai» l m h ∧ m-l=h-m) ↔ (h-l)%2=0 := by
  constructor
  · rintro ⟨m,⟨_,_,_⟩,e⟩; omega
  · intro e; exact ⟨(l+h)/2,by simp [choice]; omega,by omega⟩

end Talmud.MiddleCollateral
