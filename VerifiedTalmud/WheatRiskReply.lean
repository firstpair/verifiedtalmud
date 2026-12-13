import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 34a:1. Rav Ashi answers the concern about accidental consumption of impure terumah used as fuel for the kneader’s water.
MODEL: Treat boiled and repulsive wheat as sufficient to rule out the stated risk. Neither condition alone is claimed necessary.
-/
namespace Talmud.WheatRiskReply
open Catalog

def test (v : Person) (b r a : Prop) := v=«rav-ashi» ∧ ((b ∧ r → ¬a))

theorem criterion (b r : Prop) :
    (∀ a : Prop, test «rav-ashi» b r a → ¬a) ↔ b ∧ r := by
  constructor
  · intro h
    specialize h True
    simp [test] at h <;> grind
  · intro h a t
    exact t.2 h

theorem boundary (b r a : Prop) (h : test «rav-ashi» b r a) (q : a) :
    test «rav-ashi» (¬b) (¬r) a ↔ (b ↔ ¬r) := by
  simp [test] at * <;> grind

end Talmud.WheatRiskReply
