import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:2:6. The school of Yannai and two formulations transmitted for Simeon ben Yehotzadak. The opening formulation allows crumbs of any size, the closing one uses a dried fig.
MODEL: whole units, inclusive fig and strict meal cutoffs. Test the readings separately despite the expression לא פליגין.
-/
namespace Talmud.CrumbLimits
open Catalog

def school (v : Person) (crumbs : Prop) (n fig meal : Nat) :=
  v = «rabbi-yannai» ∧ ((crumbs ∧ n<meal) ∨ (¬crumbs ∧ n≤fig))

def report (v : Person) (opening crumbs : Prop) (n fig : Nat) :=
  v = «rabbi-shimon-b-yehotsadak» ∧ ((opening ∧ crumbs) ∨ n≤fig)

theorem sharedZone (c : Prop) (n f m : Nat) :
    (school «rabbi-yannai» c n f m ∧
      ¬ report «rabbi-shimon-b-yehotsadak» False c n f) ↔ c ∧ f<n ∧ n<m := by
  simp [school,report]
  grind

theorem unlimited (c : Prop) (n f m : Nat) :
    (report «rabbi-shimon-b-yehotsadak» True c n f ∧
      ¬school «rabbi-yannai» c n f m) ↔ c ∧ m≤n := by
  simp [school,report]
  grind

theorem coincidence (f m : Nat) (order : f<m) :
    (∀ n, school «rabbi-yannai» True n f m ↔
      report «rabbi-shimon-b-yehotsadak» False True n f) ↔ m=f+1 := by
  simp [school,report]
  constructor
  · intro h
    have := h (f+1)
    omega
  · intro h n
    omega

end Talmud.CrumbLimits
