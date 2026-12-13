import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:13:1. Simeon ben Gamliel allows sale of the cistern less the forbidden value. A report from Rav in 5:13:2 distinguishes a single vessel among vessels.
MODEL: additive integer values. Net proceeds refer to the permitted benefit of sale. No rule for the cooking case is inferred.
-/
namespace Talmud.ReservedWineValue
open Catalog

def net (v : Person) (total reserved proceeds : Nat) :=
  v = «rabban-shimon-b-gamliel-(ii)» ∧ total=reserved+proceeds

theorem possible (t r : Nat) :
    (∃ n, net «rabban-shimon-b-gamliel-(ii)» t r n) ↔ r ≤ t := by
  constructor
  · rintro ⟨n,_,h⟩
    omega
  · intro h
    exact ⟨t-r,rfl,by omega⟩

theorem aggregate (t u r s x y z : Nat)
    (a : net «rabban-shimon-b-gamliel-(ii)» t r x)
    (b : net «rabban-shimon-b-gamliel-(ii)» u s y) :
    net «rabban-shimon-b-gamliel-(ii)» (t+u) (r+s) z ↔ z=x+y := by
  simp [net] at *
  omega

def sages (v : Person) (distinct : Prop) (t r n : Nat) :=
  v = «rav» ∧ ((distinct ∧ t=r+n) ∨ (¬distinct ∧ n=0))

theorem disputed (d : Prop) (t r x y : Nat)
    (a : net «rabban-shimon-b-gamliel-(ii)» t r x)
    (b : sages «rav» d t r y) :
    (x≠y ↔ ¬d ∧ r<t) ∧ y≤x := by
  unfold net at a
  unfold sages at b
  grind

end Talmud.ReservedWineValue
