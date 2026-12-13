import VerifiedTalmud.Catalog

namespace Talmud.KingDescendants
open Catalog
set_option autoImplicit false

def child (c f : Person) :=
  c = «josiah» ∧ f = «amon» ∨ c = «hezekiah» ∧ f = «ahaz»

theorem reverse (c f : Person) (h : child c f) : ¬child f c := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold child <;> decide

theorem criterion (king : Person) :
    (∃ c, child c king) ↔ king = «amon» ∨ king = «ahaz» := by
  simp [child,exists_or]

/- A proposed test using kinship alone, disregarding direction. -/
def citedKin (x y : Person) :=
  child x y ∨ (x = «abraham» ∧ y = «ishmael») ∨ (x = «isaac» ∧ y = «esau»)

theorem cannot_invert :
    ¬∃ f : Prop → Prop,
      f (citedKin «hezekiah» «ahaz») ∧
      ¬f (citedKin «abraham» «ishmael») ∧ ¬f (citedKin «isaac» «esau») := by
  rintro ⟨f,yes,no,_⟩
  have a : citedKin «hezekiah» «ahaz» := .inl (.inr ⟨rfl,rfl⟩)
  have b : citedKin «abraham» «ishmael» := .inr (.inl ⟨rfl,rfl⟩)
  rw [propext (iff_of_true a b)] at yes
  exact no yes

end Talmud.KingDescendants
