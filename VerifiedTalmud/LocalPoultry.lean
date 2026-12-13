import VerifiedTalmud.Catalog

namespace Talmud.LocalPoultry
open Catalog
set_option autoImplicit false

/-! DISPUTE alternate accounts. Compare only the category
identified in each account, without combining them. -/
inductive Test where | wild | bird deriving DecidableEq
def barred (p : Person) (test : Test) (includeRabbinic : Prop) :=
  p = «rabbi-akiva» ∧ includeRabbinic ∨ p = «rabbi-yose-hagelili» ∧ test = .wild

theorem wild_test (r : Prop) :
    (barred «rabbi-akiva» .wild r ↔ barred «rabbi-yose-hagelili» .wild r) ↔ r := by
  simp [barred,show «rabbi-akiva» ≠ «rabbi-yose-hagelili» by decide]

theorem bird_test (r : Prop) :
    (barred «rabbi-akiva» .bird r ↔ barred «rabbi-yose-hagelili» .bird r) ↔ ¬r := by
  simp [barred,show «rabbi-yose-hagelili» ≠ «rabbi-akiva» by decide]

theorem complementary (r : Prop) :
    ¬∀ t, barred «rabbi-akiva» t r ↔ barred «rabbi-yose-hagelili» t r := by
  intro h
  exact (bird_test _).mp (h .bird) ((wild_test _).mp (h .wild))

end Talmud.LocalPoultry
