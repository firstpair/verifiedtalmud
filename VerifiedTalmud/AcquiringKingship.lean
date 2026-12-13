import VerifiedTalmud.Catalog

namespace Talmud.AcquiringKingship
open Catalog

/- SOURCE: Megillah 11a:19.
MODELING: Separate Rav's interpretation of accession from the two anonymous evaluations of Ahasuerus. Rival denotes another equally fit candidate. Money means the largesse described in the adverse version. Do not infer that every accession outside inheritance fits one evaluation. -/

def accession (p : Person) (inherited : Prop) := p=rav ∧ ¬inherited

def praise (p : Person) (inherited : Prop) (fit : Prop) (rival : Prop) := p=«ahasuerus» ∧ ¬inherited ∧ fit ∧ ¬rival

def blame (p : Person) (inherited : Prop) (fit : Prop) (paid : Prop) := p=«ahasuerus» ∧ ¬inherited ∧ ¬fit ∧ paid

theorem unclassifiedCases (inherited : Prop) (fit : Prop) (rival : Prop) (paid : Prop) : accession rav inherited → (¬praise «ahasuerus» inherited fit rival ∧ ¬blame «ahasuerus» inherited fit paid ↔ (fit ∧ rival) ∨ (¬fit ∧ ¬paid)) := by
  unfold accession praise blame at *
  grind

theorem evaluativeDivide (inherited : Prop) (fit : Prop) (rival : Prop) (paid : Prop) : (praise «ahasuerus» inherited fit rival ∨ blame «ahasuerus» inherited fit paid) → accession rav inherited ∧ (praise «ahasuerus» inherited fit rival ↔ fit) ∧ (blame «ahasuerus» inherited fit paid ↔ ¬fit) := by
  unfold accession praise blame at *
  grind

end Talmud.AcquiringKingship
