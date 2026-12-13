import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 86b:4. Rav and Shmuel distinguish a whole kor sale from one also priced by se’a.
MODEL: Count fully measured se’a up to thirty under otherwise valid delivery conditions.
-/
namespace Talmud.KorDelivery
open Catalog

def acquired (v : Person) (unitPrice : Bool) (n : Nat) :=
  if (v=«rav» ∨ v=«shmuel-(amora)») ∧ (unitPrice=true ∨ 30≤n) then n else 0

theorem split (n : Nat) (_h : n≤30) :
    acquired «rav» true n ≠ acquired «shmuel-(amora)» false n ↔ 0<n ∧ n<30 := by
  simp [acquired]; omega

theorem lastUnit (n : Nat) (h : n<30) :
    acquired «rav» false (n+1)-acquired «rav» false n=30 ↔ n=29 := by
  simp [acquired,Nat.not_le.mpr h]; split <;> omega

end Talmud.KorDelivery
