import VerifiedTalmud.Catalog

namespace Talmud.ProspectiveVows
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 10:7:1–2.
MODELING: The ruling names Eliezer. The follow-up varies the spelling. Capture only the two inference patterns and the immersion objection, without identifying an additional speaker. -/

def argument (p : Person) (undo prevent : Prop) :=
  p = Person.eliezer ∧ (undo → prevent)
def linkage (confirm prevent : Prop) := prevent → confirm

theorem conflict (undo prevent confirm : Prop) (u : undo) (c : ¬confirm)
    (e : argument Person.eliezer undo prevent) : ¬ linkage confirm prevent := by
  exact fun h => c (h (e.2 u))

theorem compatibility (undo confirm : Prop) :
    (∃ prevent : Prop, argument Person.eliezer undo prevent ∧ linkage confirm prevent)
    ↔ (undo → confirm) := by
  constructor
  · rintro ⟨_, h, k⟩ u
    exact k (h.2 u)
  · exact fun h => ⟨confirm, ⟨rfl,h⟩, fun x => x⟩

theorem immersion (cleans protects : Prop) (h : cleans) (k : ¬protects) :
    ¬ argument Person.eliezer cleans protects := by
  exact fun e => k (e.2 h)

end Talmud.ProspectiveVows
