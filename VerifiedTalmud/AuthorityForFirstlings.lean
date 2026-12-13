import VerifiedTalmud.Catalog

namespace Talmud.AuthorityForFirstlings
open Catalog

/- SOURCE: Yoma 78a:11.
MODELING: Separate the two possible answers to the question addressed to Elazar about an elder sitting in the academy. Do not supply his reply. -/

def strictRule (p : Person) (elder : Prop) (licensed : Prop) (allowed : Prop) := p=«rabbi-elazar-b-pedat» ∧ (allowed ↔ elder ∧ licensed)

def waiver (p : Person) (elder : Prop) (allowed : Prop) := p=«rabbi-elazar-b-pedat» ∧ (allowed ↔ elder)

theorem distinguishingApplicant (elder : Prop) (licensed : Prop) (allowed : Prop) : elder → ((strictRule «rabbi-elazar-b-pedat» elder licensed allowed ↔ waiver «rabbi-elazar-b-pedat» elder allowed) ↔ licensed) := by
  unfold strictRule waiver at *
  grind

theorem inferringTheReading (elder : Prop) (licensed : Prop) (allowed : Prop) : strictRule «rabbi-elazar-b-pedat» elder licensed allowed ∨ waiver «rabbi-elazar-b-pedat» elder allowed → allowed → ¬licensed → elder ∧ ¬strictRule «rabbi-elazar-b-pedat» elder licensed allowed ∧ waiver «rabbi-elazar-b-pedat» elder allowed := by
  unfold strictRule waiver at *
  grind

end Talmud.AuthorityForFirstlings
