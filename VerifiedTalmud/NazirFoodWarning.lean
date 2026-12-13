import VerifiedTalmud.Catalog

namespace Talmud.NazirFoodWarning
open Catalog

/- SOURCE: Sotah 9b:19.
MODELING: Compare reading the warning given to Samson's mother as repeating the ordinary restriction with the extra nazirite restriction in the school of Rabbi Ami's explanation. Test a single food. -/

def ordinary (normallyBarred : Prop) (eaten : Prop) := eaten → ¬normallyBarred

def augmented (normallyBarred : Prop) (nazirBarred : Prop) (eaten : Prop) := eaten → ¬normallyBarred ∧ ¬nazirBarred

theorem newContent (normallyBarred : Prop) (nazirBarred : Prop) (eaten : Prop) : ordinary normallyBarred eaten → (¬augmented normallyBarred nazirBarred eaten ↔ eaten ∧ nazirBarred) := by
  unfold ordinary augmented at *
  grind

theorem redundancyCriterion (normallyBarred : Prop) (nazirBarred : Prop) (eaten : Prop) : eaten → ((ordinary normallyBarred eaten ↔ augmented normallyBarred nazirBarred eaten) ↔ (nazirBarred → normallyBarred)) := by
  unfold ordinary augmented at *
  grind

end Talmud.NazirFoodWarning
