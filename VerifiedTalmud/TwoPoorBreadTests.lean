import VerifiedTalmud.Catalog

namespace Talmud.TwoPoorBreadTests
open Catalog

/- SOURCE: Pesachim 36a:4–5.
MODELING: Compare the exclusion based on mourning eligibility with Akiva's exclusion of dough enriched as specified. Hold all other matza requirements fixed. Tests do not imply a complete ruling. -/

def mourning (p : Person) (availableMourner : Prop) := p=«rabbi-yose-hagelili» ∧ availableMourner

def plain (p : Person) (enriched : Prop) := p=Person.akiva ∧ ¬enriched

theorem secondTitheCase (availableMourner : Prop) (enriched : Prop) : ¬availableMourner → (plain Person.akiva enriched ∧ ¬mourning «rabbi-yose-hagelili» availableMourner ↔ ¬enriched) := by
  unfold mourning plain at *
  grind

theorem sharedExclusions (availableMourner : Prop) (enriched : Prop) : ¬plain Person.akiva enriched ∧ ¬mourning «rabbi-yose-hagelili» availableMourner ↔ ¬availableMourner ∧ enriched := by
  unfold mourning plain at *
  grind

end Talmud.TwoPoorBreadTests
