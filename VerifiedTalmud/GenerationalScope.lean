import VerifiedTalmud.Catalog
/-! Yevamot 76b:8–10. DISPUTE: only the particular
ancestry condition being discussed. Count the convert as generation
one. MODEL: separate the received opinion from the attempted
a fortiori justification. No claim of a present legal status. -/
namespace Talmud.GenerationalScope
open Catalog

inductive Group | permanent | third deriving DecidableEq

def clears (shimon : Bool) (g : Group) (woman : Bool) (gen : Nat) :=
  match g with
  | .permanent => woman = true
  | .third => 3≤gen ∨ (shimon=true ∧ woman=true)

def report (p : Person) (g : Group) (woman : Bool) (n : Nat) :=
  p=«shimon-bar-yochai» ∧ clears true g woman n

theorem differs (n : Nat) (w : Bool) :
    (report «shimon-bar-yochai» .third w n ∧ ¬ clears false .third w n) ↔ w=true ∧ n<3 := by
  cases w <;> simp [report,clears]

theorem early (n : Nat) (h : n>0) :
    (report «shimon-bar-yochai» .third true n ∧ ¬ clears false .third true n) ↔ n=1 ∨ n=2 := by
  rw [differs]; simp only [true_and]
  omega

theorem inclusion (n : Nat) (w : Bool) (h : report «shimon-bar-yochai» .permanent w n) :
    report «shimon-bar-yochai» .third w n := by
  simp [report,clears] at *
  exact Or.inr h

theorem countermodel (n : Nat) (h : n<3) :
    clears false .permanent true n ∧ ¬ clears false .third true n := by
  simp [clears,h]

theorem persistence (n m : Nat) (g : Group) (w : Bool)
    (h : report «shimon-bar-yochai» g w n) (le : n≤m) : report «shimon-bar-yochai» g w m := by
  cases g <;> simp [report,clears] at *
  · exact h
  · grind

theorem third (g : Group) (w : Bool) (n : Nat) (h : 3≤n) :
    report «shimon-bar-yochai» g w n ↔ clears false g w n := by
  cases g <;> simp [report,clears,h]

end Talmud.GenerationalScope
