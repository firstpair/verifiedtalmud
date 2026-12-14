import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 63a:4. Rava infers from Rabbi Oshaya permission to convert a debt into produce subject to present stock.
MODEL: Test quantitative coverage assuming the debtor must hold the entire quantity promised at the initial rate. Use a positive integral price and exact conversion. No later price rule is inferred.
-/
namespace Talmud.ProduceDebtCover
open Catalog

def test (v w : Person) (d p s q : Nat) := v=«rava» ∧ w=«rabbi-oshaya» ∧ (0<p ∧ d=p*q ∧ q≤s)

theorem criterion (d p s q : Nat) (h : test «rava» «rabbi-oshaya» d p s q) :
    d≤p*s ∧ (d=p*s ↔ q=s) := by
  rcases h with ⟨_,_,hp,rfl,hq⟩
  constructor
  · exact Nat.mul_le_mul_left p hq
  · exact ⟨Nat.eq_of_mul_eq_mul_left hp, congrArg (p * ·)⟩

theorem boundary (d p s q k : Nat) (h : test «rava» «rabbi-oshaya» d p s q) :
    test «rava» «rabbi-oshaya» d p (s-k) q ↔ q=0 ∨ k≤s-q := by
  simp [test,«rava»,«rabbi-oshaya»] at * <;> grind

end Talmud.ProduceDebtCover
