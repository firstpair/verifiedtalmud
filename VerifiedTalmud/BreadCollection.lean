import VerifiedTalmud.Catalog

namespace Talmud.BreadCollection
open Catalog

/- SOURCE: Shabbat 156b:3.
MODELING: Use the episode approved by Samuel as a distinction between actual contribution and the appearance of contribution. Treat avoidance of shame as the stated aim only. -/

def account (p : Person) (contributed : Prop) (seen : Prop) := p=«shmuel-(amora)» ∧ ¬contributed ∧ seen

def assumption (contributed : Prop) (shamed : Prop) := ¬contributed → shamed

def appearance (seen : Prop) (shamed : Prop) := ¬seen → shamed

theorem observableParticipation (contributed : Prop) (seen : Prop) : account «shmuel-(amora)» contributed seen → ¬(seen → contributed) := by
  unfold account at *
  grind

theorem purposeOfTheArrangement (contributed : Prop) (seen : Prop) (shamed : Prop) : account «shmuel-(amora)» contributed seen → ¬shamed → ¬assumption contributed shamed ∧ appearance seen shamed := by
  unfold account assumption appearance at *
  grind

end Talmud.BreadCollection
