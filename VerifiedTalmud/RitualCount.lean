import VerifiedTalmud.Catalog

namespace Talmud.RitualCount
open Catalog
set_option autoImplicit false

/-! Tamid 26a:5–10. Textual counts. The two sons are two
positions in the reading, with no additional identification. -/
structure Reading where
  sons : Nat
  terms : Nat

def count (p : Person) (r : Reading) :=
  if p = «abaye» then some (1 + r.sons)
  else if p = «rav-ashi» then some r.terms else none

theorem agree (r : Reading) :
    count «abaye» r = count «rav-ashi» r ↔ r.terms = r.sons + 1 := by
  simp [count,«abaye»,«rav-ashi»]
  omega

theorem recover_counts (r : Reading) :
    (count «abaye» r = some 3 ∧ count «rav-ashi» r = some 3) ↔
    r.sons = 2 ∧ r.terms = 3 := by
  simp [count,«abaye»,«rav-ashi»]
  omega

/-- Use abstract labels for the four textual roles. Distinguishing
Moses from the priestly group does not distinguish its members. -/
def separate {α : Type} (moses a b c : α) :=
  moses ≠ a ∧ moses ≠ b ∧ moses ≠ c

def three {α : Type} (a b c : α) := a ≠ b ∧ b ≠ c ∧ a ≠ c

theorem possible_collapse {α : Type} (label : Person → α)
    (h : label «moses» ≠ label «aaron») :
    ∃ x y, separate (label «moses») (label «aaron») x y ∧
      ¬ three (label «aaron») x y := by
  exact ⟨label «aaron»,label «aaron»,⟨h,h,h⟩,by simp [three]⟩

theorem distinct_roles {α : Type} (label : Person → α) (x y : α)
    (h : separate (label «moses») (label «aaron») x y) :
    [label «moses»,label «aaron»,x,y].Nodup ↔ three (label «aaron») x y := by
  unfold separate at h
  simp [three]
  grind

theorem counting_terms_alone :
    ∃ r, count «rav-ashi» r = some 3 ∧
      ∃ a b c : Nat, separate 0 a b c ∧ ¬ three a b c := by
  exact ⟨⟨2,3⟩,by simp [count,«abaye»,«rav-ashi»],1,1,1,by simp [separate,three]⟩

end Talmud.RitualCount
