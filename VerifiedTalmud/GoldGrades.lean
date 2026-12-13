import VerifiedTalmud.Catalog
/-! 45a:2. CLASSIFICATION Each of Ashi’s five kinds can be ordinary or superior. Number the ten combinations starting at zero. -/
namespace Talmud.GoldGrades
open Catalog

def code (p : Person) (kind : Nat) (fine : Bool) :=
  if p = «rav-ashi» then 2*kind + (if fine then 1 else 0) else 0

theorem identify (a b : Nat) (x y : Bool) :
    code «rav-ashi» a x = code «rav-ashi» b y ↔ a = b ∧ x = y := by
  cases x <;> cases y <;> simp [code] <;> omega

theorem range (n : Nat) : (∃ k g, k < 5 ∧ code «rav-ashi» k g = n) ↔ n < 10 := by
  constructor
  · rintro ⟨k,g,h,rfl⟩; cases g <;> simp [code] <;> omega
  · intro h
    by_cases parity : n%2 = 0
    · exact ⟨n/2,false,by omega,by simp [code]; omega⟩
    · exact ⟨n/2,true,by omega,by simp [code]; omega⟩

end Talmud.GoldGrades
