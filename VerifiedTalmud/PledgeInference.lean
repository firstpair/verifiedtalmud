import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 8b:1-2. Rabbi Yitzḥak infers creditor rights from the righteousness of returning collateral.
MODEL: Treat the stated righteousness as evidence and the rhetorical question as a necessary condition, without inferring complete ownership.
-/
namespace Talmud.PledgeInference
open Catalog

def test (v : Person) (credit rights : Prop) := v=«rabbi-yitzhak» ∧ (¬rights → ¬credit)

theorem obstruction (c r : Prop) :
    ¬test «rabbi-yitzhak» c r ↔ c ∧ ¬r := by
  simp [test] at * <;> grind

theorem asymmetry (c r : Prop)  :
    ¬test «rabbi-yitzhak» r c ↔ r ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.PledgeInference
