import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfBirthTestimony
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:3:6.
MODELING: Model what is established from the woman's word alone in Yohanan's report, distinguishing a statement about whether birth occurred from one specifying sex. -/

def testimony (p : Person) (reportsBirth : Prop) (birthKnown : Prop) (sexKnown : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (birthKnown ↔ reportsBirth) ∧ ¬sexKnown

def blanket (reportsBirth : Prop) (reportsSex : Prop) (birthKnown : Prop) (sexKnown : Prop) := (reportsBirth → birthKnown) ∧ (reportsSex → sexKnown)

theorem noBlanketAcceptance (reportsBirth : Prop) (reportsSex : Prop) (birthKnown : Prop) (sexKnown : Prop) : testimony «rabbi-yochanan-b-napacha» reportsBirth birthKnown sexKnown → (blanket reportsBirth reportsSex birthKnown sexKnown ↔ ¬reportsSex) := by
  unfold testimony blanket at *
  grind

theorem independentInformation (reportsBirth : Prop) (reportsSex : Prop) (birthKnown : Prop) (sexKnown : Prop) : testimony «rabbi-yochanan-b-napacha» reportsBirth birthKnown sexKnown → reportsBirth → reportsSex → birthKnown ∧ ¬sexKnown ∧ ¬blanket reportsBirth reportsSex birthKnown sexKnown := by
  unfold testimony blanket at *
  grind

end Talmud.ScopeOfBirthTestimony
