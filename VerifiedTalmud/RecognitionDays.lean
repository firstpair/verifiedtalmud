import VerifiedTalmud.Catalog
/-! 60a:1. DISPUTE Compare the two day-based answers to the question about recognition. Leave Rav’s answer in months unconverted. -/
namespace Talmud.RecognitionDays
open Catalog

def reached (p : Person) (d : Nat) := (p = «shmuel-(amora)» ∧ 30 ≤ d) ∨ (p = «rabbi-yochanan-b-napacha» ∧ 50 ≤ d)

theorem gap (d : Nat) : (reached «shmuel-(amora)» d ∧ ¬reached «rabbi-yochanan-b-napacha» d) ↔ 30 ≤ d ∧ d < 50 := by
  have h : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reached,h,Ne.symm h]

theorem lag (n : Nat) : (∀ d, reached «shmuel-(amora)» d → reached «rabbi-yochanan-b-napacha» (d+n)) ↔ 20 ≤ n := by
  have h : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reached,h,Ne.symm h]
  constructor
  · intro t; have := t 30 (Nat.le_refl _); omega
  · intro d hn h30; omega

end Talmud.RecognitionDays
