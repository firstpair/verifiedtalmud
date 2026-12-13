import VerifiedTalmud.Catalog

namespace Talmud.KippurPayment
open Catalog
set_option autoImplicit false

/-! SOURCE payment only for damage concurrent with a qualifying act.
MODEL keep an unrelated amount separate. The alternative rule is
a hypothetical distinction, not a named ruling. -/
inductive Day where | shabbat | kippur
def bill (view : Option Person) (day : Day) (other damage : Nat) :=
  match day with
  | .shabbat => other
  | .kippur => if view = some «rabbi-nehunya-b-hakanah» then other else other + damage

theorem equality_test (v : Option Person) (x y : Nat) :
    (bill v .shabbat x y = bill v .kippur x y) ↔
    v = some «rabbi-nehunya-b-hakanah» ∨ y = 0 := by
  unfold bill
  split <;> grind

theorem one_witness (v : Option Person) :
    (∀ x y, bill v .shabbat x y = bill v .kippur x y) ↔
    v = some «rabbi-nehunya-b-hakanah» := by
  constructor
  · intro h
    simpa using (equality_test v 0 1).mp (h 0 1)
  · intro h x y
    exact (equality_test _ _ _).mpr (Or.inl h)

theorem mixed_difference (x y : Nat) :
    bill none .kippur x y - bill (some «rabbi-nehunya-b-hakanah») .kippur x y = y := by
  simp [bill]

end Talmud.KippurPayment
