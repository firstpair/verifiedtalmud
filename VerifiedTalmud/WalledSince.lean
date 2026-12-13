import VerifiedTalmud.Catalog

namespace Talmud.WalledSince
open Catalog

/- SOURCE: Megillah 2b:14–15.
MODELING: Joshua ben Korha’s Ahasuerus criterion and the earlier Joshua criterion. Assume continuous walls since construction and chronological ordering. -/

def late (p : Person) (built : Nat) (later : Nat) := p=«rabbi-yehoshua-b-korha» ∧ built≤later

def early (built : Nat) (earlier : Nat) := built≤earlier

theorem interveningCities (built : Nat) (earlier : Nat) (later : Nat) : late «rabbi-yehoshua-b-korha» built later ∧ ¬early built earlier ↔ earlier<built ∧ built≤later := by
  unfold late early at *
  grind

theorem noReverse (built : Nat) (earlier : Nat) (later : Nat) : earlier≤later → early built earlier → late «rabbi-yehoshua-b-korha» built later := by
  unfold late early at *
  grind

end Talmud.WalledSince
