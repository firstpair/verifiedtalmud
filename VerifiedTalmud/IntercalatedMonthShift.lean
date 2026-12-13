import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 9b:1. Rabban Shimon ben Gamliel’s month contrasts with a fixed thirty days.
MODEL: Use the English interpretation of חודש as twenty-nine days here. Add either period to the same starting count.
-/
namespace Talmud.IntercalatedMonthShift
open Catalog

def test (v : Person) (s : Prop) (b y : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ((s ∧ y=b+29 ∨ ¬s ∧ y=b+30))

theorem criterion (b x y : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» True b x) (k : test «rabban-shimon-b-gamliel-(ii)» False b y) :
    y=x+1 ∧ 0<x := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» False a c) :
    test «rabban-shimon-b-gamliel-(ii)» True b c ↔ b=a+1 := by
  simp [test] at * <;> grind

end Talmud.IntercalatedMonthShift
