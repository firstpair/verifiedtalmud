import VerifiedTalmud.Catalog

namespace Talmud.ThreeChains
open Catalog

/- SOURCE: Bava Kamma 80b:9.
MODELING: Represent the three mnemonic chains as first reporter, intermediary and terminal authority. Only Adda’s name lacks a secure key here, so none stands for him in the terminal slot only. -/

def chain (first middle : Person) (last : Option Person) :=
  (first = «rebbi-ahai-b-pappaios» ∧ middle = «rabbi-abba-b-pappa» ∧ last = none) ∨
  (first = «rabbi-abba-b-pappa» ∧ middle = «rebbi-hiyya-b-pappus» ∧ last = some «rebbi-ahai-b-pappaios») ∨
  (first = «rabbi-abba-b-pappa» ∧ middle = «rebbi-ahai-b-pappaios» ∧ last = some «rabbi-hanina-b-pappa»)

theorem fixes (a b m : Person) (x y : Option Person)
    (h : chain a m x) (k : chain b m y) : a=b ∧ x=y := by
  have n : «rebbi-ahai-b-pappaios» ≠ «rabbi-abba-b-pappa» := by decide
  have o : «rebbi-ahai-b-pappaios» ≠ «rebbi-hiyya-b-pappus» := by decide
  have p : «rabbi-abba-b-pappa» ≠ «rebbi-hiyya-b-pappus» := by decide
  unfold chain at *
  grind

theorem invariant (a m : Person) (x : Option Person) (h : chain a m x) :
    (a = «rabbi-abba-b-pappa» ∨ m = «rabbi-abba-b-pappa») ∧
    (a = «rebbi-ahai-b-pappaios» ∨ m = «rebbi-ahai-b-pappaios» ∨ x = some «rebbi-ahai-b-pappaios») := by
  unfold chain at h
  grind

theorem ambiguous :
    ∃ x y, chain «rabbi-abba-b-pappa» «rebbi-hiyya-b-pappus» x ∧
      chain «rabbi-abba-b-pappa» «rebbi-ahai-b-pappaios» y ∧ x ≠ y := by
  exact ⟨some «rebbi-ahai-b-pappaios»,some «rabbi-hanina-b-pappa»,
    by simp [chain], by simp [chain], by decide⟩

end Talmud.ThreeChains
