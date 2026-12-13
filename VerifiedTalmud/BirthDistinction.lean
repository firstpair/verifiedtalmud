import VerifiedTalmud.Catalog

namespace Talmud.BirthDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:4:2.
MODELING: Hizkiyah separates inclusion in one statutory clause from a separate monetary consequence. Consider only the special conception and birth sequence. -/

def account (p : Person) (conceived : Prop) (born : Prop) (included : Prop) (fine : Prop) := p=«rabbi-hizkiyah» ∧ (¬conceived ∧ born → included ∧ ¬fine)

theorem separateGrounds (conceived : Prop) (born : Prop) (included : Prop) (fine : Prop) : account «rabbi-hizkiyah» conceived born included fine → ¬conceived → born → ¬(included → fine) := by
  unfold account at *
  grind

theorem contraryAward (conceived : Prop) (born : Prop) (included : Prop) (fine : Prop) : account «rabbi-hizkiyah» conceived born included fine → fine → born → conceived := by
  unfold account at *
  grind

end Talmud.BirthDistinction
