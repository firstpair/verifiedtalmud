import VerifiedTalmud.Catalog

namespace Talmud.PlazaAscent
open Catalog
set_option autoImplicit false

/- Zero is the plaza, five the Torah scroll. Each modeled move
   spends proceeds on precisely the next listed item. -/
def path (p : Person) (start steps finish : Nat) :=
  p = «rabbi-menahem-b-r-yose» ∧ start+steps = finish ∧ finish ≤ 5

theorem available (a k : Nat) :
    (∃ b, path «rabbi-menahem-b-r-yose» a k b) ↔ a+k ≤ 5 := by
  simp [path]

theorem compose (a b c k l : Nat) (x : path «rabbi-menahem-b-r-yose» a k b)
    (y : path «rabbi-menahem-b-r-yose» b l c) :
    path «rabbi-menahem-b-r-yose» a (k+l) c := by
  have := x.2
  have e := y.2
  exact ⟨rfl,by omega⟩

theorem no_return (a b k l : Nat) (x : path «rabbi-menahem-b-r-yose» a k b)
    (y : path «rabbi-menahem-b-r-yose» b l a) : k = 0 ∧ l = 0 := by
  have := x.2
  have e := y.2
  omega

end Talmud.PlazaAscent
