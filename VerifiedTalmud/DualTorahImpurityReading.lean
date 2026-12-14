import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 15a:1-2. Reish Lakish transmits Bar Kappara’s double Torah-law reading and identifies an external pair of authorities.
MODEL: Compare what this reading establishes with a proposed precedent for mixing different legal levels. Model only the two levels and the separate attribution, leaving the external argument open.
-/
namespace Talmud.DualTorahImpurityReading
open Catalog

def test (v w : Person) (a b e : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«bar-kappara» ∧ (a ∧ b ∧ e)

theorem criterion (a b e : Prop) (h : test «rabbi-shimon-b-lakish» «bar-kappara» a b e) :
    ¬(a ∧ ¬b ∨ ¬a ∧ b) ∧ ¬test «rabbi-shimon-b-lakish» «bar-kappara» a b (¬e) := by
  simp [test,«rabbi-shimon-b-lakish»,«bar-kappara»] at * <;> grind

theorem boundary (a b e : Prop) (h : ¬test «rabbi-shimon-b-lakish» «bar-kappara» a b e) :
    test «rabbi-shimon-b-lakish» «bar-kappara» a b True ↔ a ∧ b ∧ ¬e := by
  simp [test,«rabbi-shimon-b-lakish»,«bar-kappara»] at * <;> grind

end Talmud.DualTorahImpurityReading
