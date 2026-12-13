import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 63b:3-4. Rabbah and Rav Yosef invoke the buyer’s market alternative and the answer to Abaye distinguishes a sale from a loan.
MODEL: Model only this no-advantage defense. Compare equal quantities at quoted total prices, assuming a real immediate alternative is available and the deal is a sale.
-/
namespace Talmud.MarketAlternativeLimit
open Catalog

def test (v w : Person) (s a : Prop) (p q : Nat) := v=«rabbah-b-nachmani» ∧ w=«rav-yosef-b-chiyya» ∧ (s ∧ a ∧ q≤p)

theorem criterion (s a : Prop) (p q : Nat) (h : test «rabbah-b-nachmani» «rav-yosef-b-chiyya» s a p q) :
    ¬test «rabbah-b-nachmani» «rav-yosef-b-chiyya» False a p q ∧ test «rabbah-b-nachmani» «rav-yosef-b-chiyya» s a (p+1) q := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (s a : Prop) (p q k : Nat) (h : test «rabbah-b-nachmani» «rav-yosef-b-chiyya» s a p q) :
    test «rabbah-b-nachmani» «rav-yosef-b-chiyya» s a p (q+k) ↔ k≤p-q := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.MarketAlternativeLimit
