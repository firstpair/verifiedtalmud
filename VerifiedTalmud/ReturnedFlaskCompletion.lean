import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:3:6. Rabbi Hananiah colleague of the rabbis raises a processing objection even for a full measure.
MODEL: Test the proposed analogy by counting return to unfinished stock as incomplete processing. Compare a pure quantity condition with requiring both quantity and finality. Leave the variant transmission unresolved.
-/
namespace Talmud.ReturnedFlaskCompletion
open Catalog

def test (v : Person) (r : Prop) (x q : Nat) := v=«rebbi-hananiah-the-colleague-of-the-rabbis» ∧ (q≤x ∧ ¬r)

theorem criterion (r : Prop) (x q : Nat) :
    (q≤x ∧ ¬test «rebbi-hananiah-the-colleague-of-the-rabbis» r x q) ↔ r ∧ q≤x := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) (x q k : Nat) :
    test «rebbi-hananiah-the-colleague-of-the-rabbis» r (x+k) q ↔ ¬r ∧ q-x≤k := by
  simp [test] at * <;> grind

end Talmud.ReturnedFlaskCompletion
