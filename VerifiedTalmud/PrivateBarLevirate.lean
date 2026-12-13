import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 9:1:3. Rabbi Tarfon objects that a private exception might block levirate. Rabbi Yose son of Rabbi Abun distinguishes an independent Torah bar.
MODEL: Test the objection only upon a childless death involving the excluded man as prospective levir.
-/
namespace Talmud.PrivateBarLevirate
open Catalog

def test (v : Person) (d p e : Prop) := v=«rabbi-tarfon» ∧ d ∧ p ∨ v=«rebbi-yose-b-rebbu-abun» ∧ d ∧ p ∧ ¬e

theorem criterion (d p e : Prop) :
    test «rabbi-tarfon» d p e ∧ ¬test «rebbi-yose-b-rebbu-abun» d p e ↔ d ∧ p ∧ e := by
  simp [test,«rabbi-tarfon»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (d e : Prop) :
    test «rebbi-yose-b-rebbu-abun» d True e ∧ ¬test «rebbi-yose-b-rebbu-abun» d False e ↔ d ∧ ¬e := by
  simp [test,«rabbi-tarfon»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.PrivateBarLevirate
