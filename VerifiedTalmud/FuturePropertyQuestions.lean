import VerifiedTalmud.Catalog

namespace Talmud.FuturePropertyQuestions
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:1:4.
MODELING: Test Jeremiah's general clause and Levi bar Hayyata's explicit future clause. Model two hypothetical objections, lack of express coverage and present unavailability. Leave both questions open. -/

def general (p : Person) (future : Prop) (available : Prop) (covers : Prop) := p=«rabbi-yirmeyah» ∧ (¬future ∨ covers) ∧ available

def express (p : Person) (future : Prop) (explicitTerm : Prop) (available : Prop) (covers : Prop) := p=«rabbi-levi-b-hayyata» ∧ (¬future ∨ explicitTerm ∨ covers) ∧ available

theorem effectOfWording (future : Prop) (explicitTerm : Prop) (available : Prop) (covers : Prop) : express «rabbi-levi-b-hayyata» future explicitTerm available covers ∧ ¬general «rabbi-yirmeyah» future available covers ↔ future ∧ explicitTerm ∧ ¬covers ∧ available := by
  unfold general express at *
  grind

theorem separateObjection (future : Prop) (explicitTerm : Prop) (available : Prop) (covers : Prop) : explicitTerm → (¬general «rabbi-yirmeyah» future available covers ∧ ¬express «rabbi-levi-b-hayyata» future explicitTerm available covers ↔ ¬available) := by
  unfold general express at *
  grind

end Talmud.FuturePropertyQuestions
