import VerifiedTalmud.Catalog

namespace Talmud.AdmittedDebt
open Catalog

/- SOURCE: Jerusalem Shevuot 5:2:1,4.
MODELING: Count an initial denial, then one further count per renewed
opportunity for admission. Mixed sequences are an explicit interpolation
between the two uniform examples. Do not collapse the different settings. -/

def units : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + units rest

def rationale (sage : Person) (gaps : List Bool) (n : Nat) :=
  sage = «shimon-bar-yochai» ∧ n = 1 + units gaps

theorem extremes (g : List Bool) :
    (units g = 0 ↔ ∀ b ∈ g, b = false) ∧
    (units g = g.length ↔ ∀ b ∈ g, b = true) ∧ units g ≤ g.length := by
  induction g with
  | nil => simp [units]
  | cons b rest ih =>
    have a := ih.1
    have b' := ih.2.1
    have c := ih.2.2
    cases b <;> simp [units] <;> grind

theorem one (g : List Bool) :
    rationale «shimon-bar-yochai» g 1 ↔ ∀ b ∈ g, b = false := by
  simp [rationale,(extremes g).1]

theorem every (g : List Bool) :
    rationale «shimon-bar-yochai» g (g.length+1) ↔ ∀ b ∈ g, b = true := by
  rw [← (extremes g).2.1]
  simp [rationale]
  omega

def question (sage : Person) (g : List Bool) :=
  sage = «rebbi-yudan-from-kappadokia» ∧ g.length = 4 ∧ ∀ b ∈ g, b = false

theorem five (g : List Bool) (h : question «rebbi-yudan-from-kappadokia» g)
    (n : Nat) (r : rationale «shimon-bar-yochai» g n) : n = 1 ∧ n < g.length+1 := by
  have u := (extremes g).1.mpr h.2.2
  unfold rationale at r
  unfold question at h
  omega

theorem numberAlone :
    ¬ ∃ f : Nat → Nat, ∀ g, rationale «shimon-bar-yochai» g (f (g.length+1)) := by
  rintro ⟨_,h⟩
  have a := (h [true,true,true,true]).2
  have b := (h [false,false,false,false]).2
  simp [units] at a b
  omega

theorem linkCounts (xs ys : List Bool) (m n : Nat)
    (a : rationale «shimon-bar-yochai» xs m)
    (b : rationale «shimon-bar-yochai» ys n) (gap : Bool) :
    rationale «shimon-bar-yochai» (xs ++ gap :: ys) (m + n - (if gap then 0 else 1)) := by
  have append (x y : List Bool) : units (x ++ y) = units x + units y := by
    induction x with
    | nil => simp [units]
    | cons z rest h => simp [units,h,Nat.add_assoc]
  refine ⟨rfl,?_⟩
  rw [append,units,a.2,b.2]
  cases gap <;> simp <;> omega

end Talmud.AdmittedDebt
