import VerifiedTalmud.Catalog

namespace Talmud.TabletModels
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:2:7.
MODELING: Compare the alphabetic model attributed to Yannai with Hoshaia's full text. For the limited reading count only represented textual occurrences and assume some omitted text. A script sample need not be a transcript. -/

def abbreviated (p : Person) (letters : Nat) (samples : Nat) (unrepresented : Nat) := p=«rabbi-yannai» ∧ samples+unrepresented=letters ∧ 0<unrepresented

def fullText (p : Person) (letters : Nat) (samples : Nat) := p=«rabbi-oshaya» ∧ samples=letters

theorem mutuallyExclusiveCoverage (letters : Nat) (samples : Nat) (unrepresented : Nat) : abbreviated «rabbi-yannai» letters samples unrepresented → samples<letters ∧ ¬fullText «rabbi-oshaya» letters samples := by
  unfold abbreviated fullText at *
  grind

theorem restoringTheWhole (letters : Nat) (samples : Nat) (unrepresented : Nat) : abbreviated «rabbi-yannai» letters samples unrepresented → ∀ n, (fullText «rabbi-oshaya» letters (samples+n) ↔ n=unrepresented) := by
  unfold abbreviated fullText at *
  grind

end Talmud.TabletModels
