import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 1:1:7. Resh Lakish’s Ben Azzai example is tested by contrasting general and subject-specific knowledge.
MODEL: Model the proposed qualification for the matter at hand as knowing this detail despite possible general gaps. The further rejected explanation invokes erroneous unconditional deference. This is a test of the argument, not a characterization of the actual scholar.
-/
namespace Talmud.ExpertiseLocalityTest
open Catalog

def test (v w : Person) (g d e : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«shimon-b-azzai» ∧ ((g → d) ∧ (¬g → d) ∧ ¬e)

theorem criterion (g d e : Prop) :
    test «rabbi-shimon-b-lakish» «shimon-b-azzai» g d e ↔ d ∧ ¬e := by
  simp [test,«rabbi-shimon-b-lakish»,«shimon-b-azzai»] at * <;> grind

theorem boundary (g d e : Prop) (q : test «rabbi-shimon-b-lakish» «shimon-b-azzai» g d e) :
    test «rabbi-shimon-b-lakish» «shimon-b-azzai» (¬g) d e ∧ ¬test «rabbi-shimon-b-lakish» «shimon-b-azzai» True (¬d) False ∧ ¬test «rabbi-shimon-b-lakish» «shimon-b-azzai» True True True := by
  simp [test,«rabbi-shimon-b-lakish»,«shimon-b-azzai»] at * <;> grind

end Talmud.ExpertiseLocalityTest
