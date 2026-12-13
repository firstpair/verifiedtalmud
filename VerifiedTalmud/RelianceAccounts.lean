import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:4:1-2. Rabbi Abun invokes the prohibition on testing. Rabbi Yose son of Abun distinguishes the two Temples.
MODEL: Track explanatory grounds for precautions, not historical verification of miracles or dietary advice.
-/
namespace Talmud.RelianceAccounts
open Catalog

def test (v : Person) (first mayRely : Prop) := (v=«rabbi-abun-jerusalem» ∧ ¬mayRely) ∨ (v=«rebbi-yose-b-rebbu-abun» ∧ ¬first)

theorem coincide (f r : Prop) :
    (test «rabbi-abun-jerusalem» f r ↔ test «rebbi-yose-b-rebbu-abun» f r) ↔ (f ↔ r) := by
  simp [test,«rabbi-abun-jerusalem»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem distinguish (f r : Prop) :
    test «rabbi-abun-jerusalem» f r ∧ ¬test «rebbi-yose-b-rebbu-abun» f r ↔ f ∧ ¬r := by
  simp [test,«rabbi-abun-jerusalem»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.RelianceAccounts
