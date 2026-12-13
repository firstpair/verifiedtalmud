import VerifiedTalmud.Catalog

namespace Talmud.KnowledgeAndSanctuary
open Catalog

/- SOURCE: Berakhot 33a:18–21.
MODELING: Model Rabbi Elazar's homiletic analogy using the shared placement between divine names. Keep Rabbi Ami's observation on petition order independent. -/

def argument (p : Person) (knowledge : Prop) (parallel : Prop) (likened : Prop) := p=«rabbi-elazar-b-pedat» ∧ (knowledge ∧ parallel → likened)

def stronger (knowledge : Prop) (likened : Prop) (firstPetition : Prop) := knowledge ∧ firstPetition → likened

theorem noSubstitutePremise (knowledge : Prop) (parallel : Prop) (likened : Prop) (firstPetition : Prop) : argument «rabbi-elazar-b-pedat» knowledge parallel likened ∧ ¬stronger knowledge likened firstPetition ↔ knowledge ∧ firstPetition ∧ ¬parallel ∧ ¬likened := by
  unfold argument stronger at *
  grind

theorem limitOfContraposition (knowledge : Prop) (parallel : Prop) (likened : Prop) (firstPetition : Prop) : argument «rabbi-elazar-b-pedat» knowledge parallel likened → parallel → ¬likened → ¬knowledge ∧ stronger knowledge likened firstPetition := by
  unfold argument stronger at *
  grind

end Talmud.KnowledgeAndSanctuary
