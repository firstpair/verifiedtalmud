import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 79b:10. Meir explains the fourfold and fivefold figures through lost labor. Johanan ben Zakkai in 79b:11 appeals to dignity.
MODEL: binary explanations of the two stated multipliers, holding qualifying conditions fixed. Off-pattern inputs are diagnostic only.
-/
namespace Talmud.AnimalMultipliers
open Catalog

def factor (v : Person) (work carried : Bool) (n : Nat) :=
  (v = «rabbi-meir» ∧ n = if work then 5 else 4) ∨
  (v = «rabban-yochanan-b-zakkai» ∧ n = if carried then 4 else 5)

theorem identifiable (w c : Bool) :
    (∀ n, factor «rabbi-meir» w c n ↔ factor «rabban-yochanan-b-zakkai» w c n) ↔
      w ≠ c := by
  cases w <;> cases c <;> simp [factor,«rabbi-meir»,«rabban-yochanan-b-zakkai»]
  all_goals exact ⟨4,by decide⟩

def total (oxen sheep : Nat) := 5*oxen + 4*sheep

theorem inferComposition (o s n t x y : Nat) (h : n=o+s)
    (ox : factor «rabbi-meir» true false x)
    (sheep : factor «rabbi-meir» false true y)
    (k : t=x*o + y*s) :
    o=t-4*n ∧ s=5*n-t := by
  simp [factor,«rabbi-meir»,«rabban-yochanan-b-zakkai»] at ox sheep
  subst x y
  omega

theorem compatible (n t : Nat) :
    (∃ o s, n=o+s ∧ t=total o s) ↔ 4*n≤t ∧ t≤5*n := by
  unfold total
  constructor
  · rintro ⟨o,s,_,_⟩
    omega
  · intro h
    exact ⟨t-4*n,5*n-t,by omega⟩

end Talmud.AnimalMultipliers
