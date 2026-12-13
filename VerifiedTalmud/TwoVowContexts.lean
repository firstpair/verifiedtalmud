import VerifiedTalmud.Catalog

namespace Talmud.TwoVowContexts
open Catalog

/- SOURCE: Ketubot 71a:3–5.
MODELING: For unspecified vows compare Rav's demand for immediate action and Shmuel's willingness to wait. Test the intermediate hypothesis keyed to availability of a trustee. -/

def ravAnswer (p : Person) (immediate : Prop) := p=rav ∧ immediate

def shmuelAnswer (p : Person) (immediate : Prop) := p=«shmuel-(amora)» ∧ ¬immediate

def intermediate (trustee : Prop) (immediate : Prop) := immediate ↔ ¬trustee

theorem whichEvidenceMatters (trustee : Prop) (immediate : Prop) : (ravAnswer rav immediate → (¬intermediate trustee immediate ↔ trustee)) ∧ (shmuelAnswer «shmuel-(amora)» immediate → (¬intermediate trustee immediate ↔ ¬trustee)) := by
  unfold ravAnswer shmuelAnswer intermediate at *
  grind

theorem independenceOfTheReports (trustee : Prop) (immediate : Prop) : intermediate trustee immediate → ((ravAnswer rav immediate ∧ ¬trustee) ∨ (shmuelAnswer «shmuel-(amora)» immediate ∧ trustee)) := by
  unfold ravAnswer shmuelAnswer intermediate at *
  grind

end Talmud.TwoVowContexts
