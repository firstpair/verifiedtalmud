import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 43a:10-11. Rabba distinguishes later consumption or breakage by the robber from spontaneous breakage.
MODEL: One barrel appreciated between taking and loss. Compare the two assessment dates without extrapolating to falling prices.
-/
namespace Talmud.WineAppreciation
open Catalog

def due (v : Person) (active : Bool) (old now : Nat) :=
  if v=«rabbah-b-nachmani» ∧ active then now else old

theorem difference (a b : Nat) (h : a≤b) :
    due «rabbah-b-nachmani» true a b = due «rabbah-b-nachmani» false a b + (b-a) := by
  simp [due]; omega

theorem identify (b : Bool) (n : Nat) (h : n>0) :
    due «rabbah-b-nachmani» b n (4*n) = 4*n ↔ b=true := by
  cases b <;> simp [due] <;> omega

end Talmud.WineAppreciation
