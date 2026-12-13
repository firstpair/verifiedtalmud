import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 6b:8-10. Abaye invokes Rava’s tally initially fit for ten to test the uncertainty argument.
MODEL: Compare initial eligibility and final count after losses. No broader rule about doubtful animals is inferred.
-/
namespace Talmud.CountableTen
open Catalog

def covers (v : Person) (initial loss : Nat) :=
  v=«rava» ∧ 10≤initial ∧ initial-loss<10

theorem shortfall (n k : Nat) :
    covers «rava» n k ↔ 10≤n ∧ n<10+k := by
  simp [covers]; omega

theorem one (n : Nat) :
    covers «rava» n 1 ↔ n=10 := by
  simp [covers]; omega

end Talmud.CountableTen
