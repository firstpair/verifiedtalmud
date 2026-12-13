import VerifiedTalmud.Catalog

/-! Taanit 12b:14–13a:1. MODEL: divide the day into equal abstract
ticks, without rounding. Compare Abaye's order with a reversal of the
two half-days. Ezra's evidence bears on order, not the lengths. -/
namespace Talmud.DayQuarters
open Catalog
structure Plan where
  civic : Nat
  reading : Nat
  prayer : Nat
  civicFirst : Bool

def fractions (d : Nat) (x : Plan) :=
  x.civic + x.reading + x.prayer = d ∧ 4*x.reading = d ∧ 4*x.prayer = d

def taught (p : Person) (d : Nat) (x : Plan) :=
  p = «abaye» ∧ fractions d x ∧ x.civicFirst
def start (x : Plan) := if x.civicFirst then x.civic + x.reading else x.reading
def order (witness : Person) (x : Plan) :=
  witness = «ezra» ∧ x.civic ≤ start x

theorem forced (x : Plan) (d : Nat) (h : fractions d x) :
    x.reading = x.prayer ∧ x.civic = 2*x.prayer ∧ d = 2*x.civic := by
  unfold fractions at h; omega

theorem integral (d : Nat) :
    (∃ x, taught «abaye» d x) ↔ d % 4 = 0 := by
  constructor
  · rintro ⟨_,_,⟨_,_,h⟩,_⟩; omega
  · intro h
    refine ⟨⟨d/2,d/4,d/4,true⟩,rfl,?_,rfl⟩
    simp [fractions]; omega

theorem unique_plan (x y : Plan) (d : Nat) (h : taught «abaye» d x)
    (k : taught «abaye» d y) : x = y := by
  cases x; cases y
  simp [taught,fractions] at *
  grind

theorem underdetermination (x : Plan) (d : Nat) (h : fractions d x) (hd : 0 < d) :
    ∃ y, fractions d y ∧ start y ≠ start x := by
  refine ⟨{x with civicFirst := !x.civicFirst},h,?_⟩
  have := forced x d h
  cases e : x.civicFirst <;> simp [start,e] <;> omega

theorem resolves (x : Plan) (d : Nat) (h : fractions d x) (hd : 0 < d) :
    order «ezra» x ↔ taught «abaye» d x := by
  have := forced x d h
  cases e : x.civicFirst <;> simp [taught,order,start,h,e] <;> omega

theorem residual (x : Plan) (d : Nat) (h : taught «abaye» d x) :
    4 * start x = 3*d ∧ d - start x = x.reading := by
  have := forced x d h.2.1
  simp [start,h.2.2]; omega

theorem reversed_distance (x y : Plan) (d : Nat) (h : taught «abaye» d x)
    (k : fractions d y) (u : ¬ order «ezra» y) :
    start x = start y + x.civic := by
  have := forced x d h.2.1
  have := forced y d k
  simp [order,start] at u
  cases e : y.civicFirst <;> simp [start,e,h.2.2] at * <;> omega

theorem zero_exception :
    ∃ x, fractions 0 x ∧ order «ezra» x ∧ ¬ taught «abaye» 0 x :=
  ⟨⟨0,0,0,false⟩,by simp [fractions,order,start,taught]⟩
end Talmud.DayQuarters
