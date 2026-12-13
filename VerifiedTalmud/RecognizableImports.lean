import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 8:3:1-3. Rabbi Yose son of Rabbi Abun illustrates recognizable imports in the exception to restrictions on measured sales.
MODEL: Test only this exception, with fixed sabbatical circumstances and no independent permissions.
-/
namespace Talmud.RecognizableImports
open Catalog

def test (v : Person) (imported known measured : Prop) := ¬measured ∨ (v=«rebbi-yose-b-rebbu-abun» ∧ imported ∧ known)

theorem necessary (i k : Prop) :
    (test «rebbi-yose-b-rebbu-abun» i k True ↔ test «rebbi-yose-b-rebbu-abun» i k False) ↔ i ∧ k := by
  simp [test] at * <;> grind

theorem loss (i m : Prop) :
    (test «rebbi-yose-b-rebbu-abun» i True m ∧ ¬test «rebbi-yose-b-rebbu-abun» i False m) ↔ i ∧ m := by
  simp [test] at * <;> grind

end Talmud.RecognizableImports
