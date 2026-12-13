import VerifiedTalmud.Catalog

namespace Talmud.ScrollInAlley
open Catalog

/- SOURCE: Shabbat 117b:1.
MODELING: In a three-walled alley, keep fixed Rav Ashi's explanation of Rabbi Eliezer and compare food requiring two side posts with the scroll requiring one. Assume adding posts never disqualifies. -/

def scroll (p : Person) (posts : Nat) := p=«rav-ashi» ∧ 1≤posts

def food (p : Person) (posts : Nat) := p=Person.eliezer ∧ 2≤posts

theorem specialAlley (posts : Nat) : scroll «rav-ashi» posts ∧ ¬food Person.eliezer posts ↔ posts=1 := by
  unfold scroll food at *
  grind

theorem nextThreshold (posts : Nat) : scroll «rav-ashi» posts → ¬food Person.eliezer posts → scroll «rav-ashi» (posts+1) ∧ food Person.eliezer (posts+1) ∧ posts+1=2 := by
  unfold scroll food at *
  grind

end Talmud.ScrollInAlley
