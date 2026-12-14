import VerifiedTalmud.Catalog

namespace Talmud.RepairAllowance
open Catalog

/- SOURCE: Bava Kamma 52a:10.
MODELING: Use elapsed time strictly below an allowance. Model Yohanan's successive tasks by nonoverlapping durations after notification. -/

def shorter (p : Person) (notice : Nat) (elapsed : Nat) := p=«shmuel-(amora)» ∧ elapsed<notice

def longer (p : Person) (notice : Nat) (hiring : Nat) (cutting : Nat) (covering : Nat) (elapsed : Nat) := p=«rabbi-yochanan-b-napacha» ∧ elapsed<notice+hiring+cutting+covering

theorem noEarlierExpiration (notice : Nat) (hiring : Nat) (cutting : Nat) (covering : Nat) (elapsed : Nat) : shorter «shmuel-(amora)» notice elapsed → longer «rabbi-yochanan-b-napacha» notice hiring cutting covering elapsed := by
  unfold shorter longer at *
  grind

theorem distinctDeadlines (notice : Nat) (hiring : Nat) (cutting : Nat) (covering : Nat) : longer «rabbi-yochanan-b-napacha» notice hiring cutting covering notice ∧ ¬shorter «shmuel-(amora)» notice notice ↔ 0<hiring ∨ 0<cutting ∨ 0<covering := by
  unfold shorter longer at *
  grind

end Talmud.RepairAllowance
