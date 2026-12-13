import VerifiedTalmud.Catalog

namespace Talmud.SoupDirection
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:9:1.
MODELING: Compare the two directed extensions from groats to soup and from soup to garlic. Use three distinct foods and include each food itself. Test transitivity of just these stated links. -/

inductive Food where
  | groats | soup | garlic
  deriving DecidableEq

def covers (p : Option Person) (a b : Food) :=
  a=b ∨ (p≠some «rabbi-yose-b-chalafta» ∧ ((a=.groats ∧ b=.soup) ∨ (a=.soup ∧ b=.garlic)))

theorem chain : covers none .groats .soup ∧ covers none .soup .garlic ∧ ¬covers none .groats .garlic := by
  unfold covers; decide

theorem compose (a b c : Food) (h : covers (some «rabbi-yose-b-chalafta») a b) (k : covers (some «rabbi-yose-b-chalafta») b c) : covers (some «rabbi-yose-b-chalafta») a c := by
  unfold covers at *
  grind

end Talmud.SoupDirection
