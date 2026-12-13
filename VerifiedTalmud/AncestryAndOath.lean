import VerifiedTalmud.Catalog

namespace Talmud.AncestryAndOath
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 1:4:4.
MODELING: Treat Zeira's two questions as testing two distinct proposed conditions on the declaration. Forebears means the patriarchs are the speaker's ancestors. No final answer is presumed. -/

def ancestry (p : Person) (forebears : Prop) (eligible : Prop) := p=«rav-zera» ∧ (eligible → forebears)

def direct (addressee : Prop) (eligible : Prop) := eligible → addressee

theorem distinguishingPremises (forebears : Prop) (addressee : Prop) (eligible : Prop) : ancestry «rav-zera» forebears eligible ∧ ¬direct addressee eligible ↔ eligible ∧ forebears ∧ ¬addressee := by
  unfold ancestry direct at *
  grind

theorem noEquivalenceFromExclusion (eligible : Prop) : ¬eligible → ancestry «rav-zera» True eligible ∧ direct False eligible ∧ ancestry «rav-zera» False eligible ∧ direct True eligible := by
  unfold ancestry direct at *
  grind

end Talmud.AncestryAndOath
