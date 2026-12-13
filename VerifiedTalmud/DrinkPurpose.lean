import VerifiedTalmud.Catalog

namespace Talmud.DrinkPurpose
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 14:3:1.
MODELING: Compare the ordinary beverage rule with the two exceptions and the stated thirst allowance for the named water. This is a textual Sabbath classification only. -/

def baseline (ordinary : Prop) (water : Prop) (roots : Prop) := ordinary ∧ ¬water ∧ ¬roots

def expanded (ordinary : Prop) (water : Prop) (roots : Prop) (thirst : Prop) := (ordinary ∧ ¬water ∧ ¬roots) ∨ (water ∧ thirst)

theorem addedPermission (ordinary : Prop) (water : Prop) (roots : Prop) : ¬(expanded ordinary water roots True ↔ expanded ordinary water roots False) ↔ water := by
  unfold expanded at *
  grind

theorem otherException (ordinary : Prop) (water : Prop) (roots : Prop) (thirst : Prop) : roots → ¬water → ¬baseline ordinary water roots ∧ ¬expanded ordinary water roots thirst := by
  unfold baseline expanded at *
  grind

end Talmud.DrinkPurpose
