import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 25a:11. The Gemara distinguishes Shmuel’s post-factum valuation ruling from prospective authorization.
MODEL: Represent two completed redemptions at the reported valuation. Both take effect under the report. Compare this with the weaker premise that authorized redemptions take effect.
-/
namespace Talmud.RedemptionAfterFact
open Catalog

def test (v : Person) (first second : Prop) := v=«shmuel-(amora)» ∧ first ∧ second

theorem weaker (a b x y : Prop) (h : test «shmuel-(amora)» a b) :
    (x → a) ∧ (y → b) := by
  simp [test] at * <;> grind

theorem invalidReverse (a b x y : Prop) (h : test «shmuel-(amora)» a b) :
    ¬((a → x) ∧ (b → y)) ↔ ¬x ∨ ¬y := by
  simp [test] at * <;> grind

end Talmud.RedemptionAfterFact
