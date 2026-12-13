import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 113b:2. Rav Yosef identifies the wicked here as thieves in the discussion of prohibited goods.
MODEL: Formalize the presence condition for the implication only. No converse about wrath and no judgment of individuals.
-/
namespace Talmud.RetainedGoods
open Catalog

def test (v : Person) (cases resolved : Nat) (wrath : Prop) := v=«rav-yosef-b-chiyya» ∧ (resolved<cases → wrath)

theorem criterion (c r : Nat) (w : Prop) (h : test «rav-yosef-b-chiyya» c r w) (k : ¬w) :
    ∀ n, c≤r+n := by
  simp [test] at * <;> grind

theorem boundary (c r : Nat) :
    (∀ w : Prop, test «rav-yosef-b-chiyya» c r w) ↔ c≤r := by
  constructor
  · intro h
    exact criterion c r False (h False) id 0
  · intro h w
    simp [test] <;> grind

end Talmud.RetainedGoods
