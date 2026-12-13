import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:4:4. Rabbi Yose bar Abun points to omission from two lists when testing a proposed explanation of the Terumot attribution.
MODEL: Model the suggested exhaustive classification in which an applicable case belongs to the first or second list according to validity. Test the omissions without resolving editorial wording.
-/
namespace Talmud.OmittedTerumaCase
open Catalog

def test (v : Person) (e f g : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (e → (f ∨ g))

theorem criterion (f g : Prop) :
    (test «rebbi-yose-b-rebbu-abun» False f g ∧ ¬test «rebbi-yose-b-rebbu-abun» True f g) ↔ ¬f ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (e f g : Prop) (h : test «rebbi-yose-b-rebbu-abun» e f g) (q : e) :
    (¬f → g) ∧ (test «rebbi-yose-b-rebbu-abun» e False g ∧ test «rebbi-yose-b-rebbu-abun» e f False ↔ f ∧ g) := by
  simp [test] at * <;> grind

end Talmud.OmittedTerumaCase
