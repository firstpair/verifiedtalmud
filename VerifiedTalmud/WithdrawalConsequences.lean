import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 48a:1-3. Rava distinguishes words alone from words backed by money.
MODEL: Compare transactions abandoned before formal acquisition. Count distinct cases under the stronger censure, excluding ordinary displeasure.
-/
namespace Talmud.WithdrawalConsequences
open Catalog

def strong (v : Person) (total wordsOnly : Nat) :=
  if v=«rava» then total-wordsOnly else 0

theorem inverse (n k w : Nat) (h : w≤n) :
    strong «rava» n w=k ↔ n=k+w := by
  simp [strong]; omega

theorem loss :
    ¬∃ f : Nat → Nat, ∀ n w, w≤n → strong «rava» n w=f n := by
  rintro ⟨f,h⟩; have a:=h 1 0 (by decide); have b:=h 1 1 (by decide); simp [strong] at a b; omega

end Talmud.WithdrawalConsequences
