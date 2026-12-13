import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 9:6:2. Yohanan reports Yannai’s distinction between a greeting with or without the joining conjunction. Resh Lakish covers the whole document either way.
MODEL: Count preceding clauses reached by a signature after one final greeting. Exclude independent formulae.
-/
namespace Talmud.GreetingScope
open Catalog

def scope (v : Person) (joined : Bool) (preceding : Nat) :=
  if v=«rabbi-shimon-b-lakish» ∨ joined then preceding+1 else 1

theorem gap (j : Bool) (n : Nat) :
    scope «rabbi-shimon-b-lakish» j n - scope «rabbi-yannai» j n = if j then 0 else n := by
  cases j <;> simp [scope,«rabbi-shimon-b-lakish»,«rabbi-yannai»]

theorem diagnostic (j : Bool) (n : Nat) :
    scope «rabbi-yannai» j n < scope «rabbi-shimon-b-lakish» j n ↔ j=false ∧ 0<n := by
  cases j <;> simp [scope,«rabbi-shimon-b-lakish»,«rabbi-yannai»] <;> omega

theorem lossOfInformation (n m : Nat) (h : n≠m) :
    scope «rabbi-yannai» false n = scope «rabbi-yannai» false m ∧
      scope «rabbi-shimon-b-lakish» false n ≠ scope «rabbi-shimon-b-lakish» false m := by
  simp [scope,«rabbi-shimon-b-lakish»,«rabbi-yannai»,h]

end Talmud.GreetingScope
