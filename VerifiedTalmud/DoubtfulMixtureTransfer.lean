import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:8:12. The report in Rabbi Shmuel bar Rav Isaac’s name distinguishes the doubtful mixture from certain produce.
MODEL: Test only the stated obstacle to eating until both heave and tithes are taken, with the exemption removing this particular obstacle alone.
-/
namespace Talmud.DoubtfulMixtureTransfer
open Catalog

def test (v : Person) (c h t : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ ((c → h ∧ t))

theorem criterion (h t : Prop) :
    test «rabbi-shmuel-b-yitzhak» False h t ∧ ¬test «rabbi-shmuel-b-yitzhak» True h t ↔ ¬h ∨ ¬t := by
  simp [test] at * <;> grind

theorem boundary (c h t : Prop) :
    test «rabbi-shmuel-b-yitzhak» c True t ∧ ¬test «rabbi-shmuel-b-yitzhak» c h True ↔ c ∧ t ∧ ¬h := by
  simp [test] at * <;> grind

end Talmud.DoubtfulMixtureTransfer
