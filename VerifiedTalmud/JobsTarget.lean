import VerifiedTalmud.Catalog

namespace Talmud.JobsTarget
open Catalog

/- SOURCE: Bava Batra 16a:11.
MODELING: Compare Eliezer’s bowl metaphor read as a challenge to divine governance with Joshua’s restriction to Satan. -/

def challenge (p : Person) (divine : Prop) := p=Person.eliezer ∧ divine

def limited (p : Person) (divine : Prop) (satan : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ satan ∧ ¬divine

theorem exclusivity (divine : Prop) (satan : Prop) : challenge Person.eliezer divine → ¬limited «rabbi-yehoshua-b-hananyah» divine satan := by
  unfold challenge limited at *
  grind

theorem exhaustionPremise (divine : Prop) (satan : Prop) : ¬challenge Person.eliezer divine → (limited «rabbi-yehoshua-b-hananyah» divine satan ↔ divine ∨ satan) := by
  unfold challenge limited at *
  grind

end Talmud.JobsTarget
