import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:4:3. Rabbi Yose son of Rabbi Abun limits the next-day harvest after a Sabbath festival to ears needed for dough.
MODEL: Compare this restriction to the proposed next-day harvest with the calendar exception kept fixed.
-/
namespace Talmud.HarvestFestivalEars
open Catalog

def test (v : Person) (s d q : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (s ∧ (q → d))

theorem criterion (s d : Prop) :
    test «rebbi-yose-b-rebbu-abun» s d False ∧ ¬test «rebbi-yose-b-rebbu-abun» s d True ↔ s ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (d q : Prop) :
    test «rebbi-yose-b-rebbu-abun» True d q ∧ ¬test «rebbi-yose-b-rebbu-abun» False d q ↔ d ∨ ¬q := by
  simp [test] at * <;> grind

end Talmud.HarvestFestivalEars
