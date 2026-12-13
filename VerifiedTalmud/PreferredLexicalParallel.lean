import VerifiedTalmud.Catalog

namespace Talmud.PreferredLexicalParallel
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:13:2.
MODELING: Consider Akiva's ranking of verbal analogies. One comparator shares the verb with inflectional change and another repeats the whole form. Only their relative evidentiary ranking is modeled. -/

def loose (commonVerb : Prop) := commonVerb

def exactMatch (p : Person) (commonVerb : Prop) (identicalForm : Prop) := p=Person.akiva ∧ commonVerb ∧ identicalForm

def choice (available : Prop) (commonVerb : Prop) (identicalForm : Prop) := available ∧ commonVerb ∧ identicalForm

theorem inflectionMatters (commonVerb : Prop) (identicalForm : Prop) : loose commonVerb ∧ ¬exactMatch Person.akiva commonVerb identicalForm ↔ commonVerb ∧ ¬identicalForm := by
  unfold loose exactMatch at *
  grind

theorem availabilityLimit (available : Prop) (commonVerb : Prop) : available → (¬(choice available commonVerb True ↔ choice available commonVerb False) ↔ loose commonVerb) := by
  unfold loose choice at *
  grind

end Talmud.PreferredLexicalParallel
