import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:1:4. Mattaniah explains why first tithe can precede challah while second does not. Both are earlier at the threshing floor, but only the first has the additional designation reshit.
MODEL: Reconstruct the two factors as a conjunctive test for precedence here. Set aside the earlier dispute over whether the Mishnah is chronological.
-/
namespace Talmud.ChallahOrder
open Catalog

def priority (v : Person) (earlier reshit : Prop) :=
  v = «rebbi-mattaniah» ∧ earlier ∧ reshit

theorem separates (a r s : Prop) :
    (priority «rebbi-mattaniah» a r ∧ ¬ priority «rebbi-mattaniah» a s) ↔
    a ∧ r ∧ ¬ s := by
  simp [priority]
  grind

theorem noTimingOnly (rule : Prop → Prop) :
    ¬ ((rule True ↔ priority «rebbi-mattaniah» True True) ∧
    (rule True ↔ priority «rebbi-mattaniah» True False)) := by
  simp [priority]

theorem priorNotSufficient :
    ∃ a r, a ∧ ¬ priority «rebbi-mattaniah» a r := by
  exact ⟨True,False,by simp [priority]⟩

end Talmud.ChallahOrder
