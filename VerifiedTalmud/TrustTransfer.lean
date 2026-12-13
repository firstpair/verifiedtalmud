import VerifiedTalmud.Catalog

namespace Talmud.TrustTransfer
open Catalog

/- SOURCE: Jerusalem Talmud Peah 8:2:3.
MODELING: Compare Rabbi Eliezer's general transfer of credibility with the suggestion that this case has a particular ground. -/

def general (p : Person) (second : Prop) (first : Prop) := p=Person.eliezer ∧ (second → first)

def particular (first : Prop) (special : Prop) := special → first

theorem underdeterminedSource (second : Prop) (first : Prop) (special : Prop) : special → particular first special → general Person.eliezer second first := by
  unfold general particular at *
  grind

theorem discriminatingRecord (second : Prop) (first : Prop) (special : Prop) : particular first special ∧ ¬general Person.eliezer second first ↔ ¬special ∧ second ∧ ¬first := by
  unfold general particular at *
  grind

end Talmud.TrustTransfer
