import VerifiedTalmud.Catalog

namespace Talmud.OrchardCriterion
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 6:3:1.
MODELING: For the unoccupied portion of a support, compare the default fruit criterion, Meir’s olive and fig list, and Yose’s ordinary orchard practice. Restrict to the initial permission and exclude later vine growth. -/

def fruit (p : Option Person) (bears named orchard : Prop) :=
  (p=none ∧ bears) ∨ (p=some «rabbi-meir» ∧ named) ∨
  (p=some «rabbi-yose-b-chalafta» ∧ orchard)

theorem agreement (b n o : Prop) :
    (fruit (some «rabbi-meir») b n o ↔ fruit (some «rabbi-yose-b-chalafta») b n o) ↔
    (n ↔ o) := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [fruit,h,Ne.symm h]

theorem allThree (b n o : Prop) :
    (fruit none b n o ∧ fruit (some «rabbi-meir») b n o ∧
    fruit (some «rabbi-yose-b-chalafta») b n o) ↔ b ∧ n ∧ o := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [fruit,h,Ne.symm h]

theorem orchardCase (b n o : Prop) (e : n → o) :
    fruit (some «rabbi-meir») b n o → fruit (some «rabbi-yose-b-chalafta») b n o := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simpa [fruit,h,Ne.symm h]
    using e

end Talmud.OrchardCriterion
