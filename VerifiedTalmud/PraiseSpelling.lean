import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 3:10:2. Rav's report about Meir's Psalms is used to recover the division of opinions.
MODEL: Assume opposite parses and that permission to erase identifies the single-word reading, as in the inference.
-/
namespace Talmud.PraiseSpelling
open Catalog

def matchesReport (a b : Person) (splitA splitB : Prop) :=
  a=«rav» ∧ b=«shmuel-(amora)» ∧ (splitA ↔ ¬splitB) ∧ ¬splitA

theorem assign (r s : Prop) :
    matchesReport «rav» «shmuel-(amora)» r s ↔ ¬r ∧ s := by
  simp [matchesReport]; grind

theorem necessity :
    ∃ r s : Prop, (r ↔ ¬s) ∧ ¬ matchesReport «rav» «shmuel-(amora)» r s := by
  exact ⟨True,False,by simp [matchesReport]⟩

end Talmud.PraiseSpelling
