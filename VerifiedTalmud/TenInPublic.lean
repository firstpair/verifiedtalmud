import VerifiedTalmud.Catalog
/-! 74b:2–3. MINIMUM Compare the numerical condition and the composition of a group in Yirmeya’s question. -/
namespace Talmud.TenInPublic
open Catalog

def publicAct (p : Person) (members : Nat) := p = «rabbi-yochanan-b-napacha» ∧ 10 ≤ members

theorem exactTen (j other : Nat) (h : j+other = 10) :
    publicAct «rabbi-yochanan-b-napacha» j ↔ other = 0 := by simp [publicAct]; omega

theorem short (n : Nat) :
    (¬publicAct «rabbi-yochanan-b-napacha» n ∧ publicAct «rabbi-yochanan-b-napacha» (n+1)) ↔ n = 9 := by
  simp [publicAct]; omega

end Talmud.TenInPublic
