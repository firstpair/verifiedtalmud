import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 16b:29. Rav Nahman corrects his teaching. Compare Yose son of Judah (16b:24).
MODEL: one to three travelers. Compare allowances for exactly the area needed, without surplus space.
-/
namespace Talmud.CaravanRetraction
open Catalog

def allowance (v : Person) (n need grant : Nat) :=
  1 ≤ n ∧ n ≤ 3 ∧
    ((v = «rabbi-yose-b-yehudah» ∧ grant = if n=3 then 6 else 2) ∨
     (v = «rav-nachman-b-yaakov» ∧ grant = if n=3 then need else 2))

theorem exactDifference (n d a b : Nat) (h : allowance «rabbi-yose-b-yehudah» n d a)
    (k : allowance «rav-nachman-b-yaakov» n d b) :
    (a ≠ b ↔ n=3 ∧ d ≠ 6) ∧ (a < b ↔ n=3 ∧ 6 < d) := by
  simp [allowance,«rabbi-yose-b-yehudah»,«rav-nachman-b-yaakov»] at *
  by_cases e : n = 3 <;> simp [e] at * <;> omega

theorem insufficient (n d a b : Nat) (h : allowance «rabbi-yose-b-yehudah» n d a)
    (k : allowance «rav-nachman-b-yaakov» n d b) :
    (d ≤ b ∧ d > a) ↔ n=3 ∧ 6 < d := by
  simp [allowance,«rabbi-yose-b-yehudah»,«rav-nachman-b-yaakov»] at *
  by_cases e : n = 3 <;> simp [e] at * <;> omega

theorem uncapped (cap : Nat) :
    ∃ d b, allowance «rav-nachman-b-yaakov» 3 d b ∧ cap < b := by
  exact ⟨cap+1,cap+1,⟨by decide,by decide,Or.inr ⟨rfl,rfl⟩⟩,by omega⟩

end Talmud.CaravanRetraction
