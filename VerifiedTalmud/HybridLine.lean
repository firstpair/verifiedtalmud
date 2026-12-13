import VerifiedTalmud.Catalog

namespace Talmud.HybridLine
open Catalog
set_option autoImplicit false

inductive Stock where | horse | donkey
structure Line where
  mother : Stock
  father : Stock

def together (p : Person) (a b : Line) :=
  p = «rabbi-yehudah-b-ilai» ∧ a.mother = b.mother

theorem substitution (a b : Line) :
    (∀ c, together «rabbi-yehudah-b-ilai» a c ↔ together «rabbi-yehudah-b-ilai» b c) ↔
    a.mother = b.mother := by
  simp [together]
  constructor
  · intro h
    exact (h b).mpr rfl
  · intro h
    simp [h]

theorem three_lines (a b c : Line) :
    together «rabbi-yehudah-b-ilai» a b ∨ together «rabbi-yehudah-b-ilai» b c ∨
    together «rabbi-yehudah-b-ilai» a c := by
  simp [together]
  cases a.mother <;> cases b.mother <;> cases c.mother <;> simp

theorem reciprocal :
    ¬together «rabbi-yehudah-b-ilai» ⟨.horse,.donkey⟩ ⟨.donkey,.horse⟩ := by
  simp [together]

end Talmud.HybridLine
