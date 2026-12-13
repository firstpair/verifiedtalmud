import VerifiedTalmud.Catalog

namespace Talmud.OutsideTestimony
open Catalog
set_option autoImplicit false

/-! SOURCE 3a:8–9. MODELING restrict the witness relation to four
specific examples. No inference about the truth of the testimony. -/
def speaks (w s : Person) :=
  w = «nimrod» ∧ s = «abraham» ∨ w = «laban» ∧ s = «jacob» ∨
  w = «nebuchadnezzar» ∧ s = «chananiah-mishael-and-azariah» ∨
  w = «darius» ∧ s = «daniel»
def covers (called : Person → Prop) (s : Person) :=
  ∃ w, called w ∧ speaks w s

theorem first_pair (called : Person → Prop) :
    (covers called «abraham» ∧ covers called «jacob») ↔
      called «nimrod» ∧ called «laban» := by
  simp [covers,speaks,Catalog.abraham,Catalog.jacob,Catalog.«chananiah-mishael-and-azariah»,Catalog.daniel]

theorem second_pair (called : Person → Prop) :
    (covers called «chananiah-mishael-and-azariah» ∧ covers called «daniel») ↔
      called «nebuchadnezzar» ∧ called «darius» := by
  simp [covers,speaks,Catalog.abraham,Catalog.jacob,Catalog.«chananiah-mishael-and-azariah»,Catalog.daniel]

theorem all_examples_insufficient :
    ∃ observed : Person → Prop, (∀ w s, speaks w s → observed s) ∧
      ¬∀ s, observed s := by
  refine ⟨fun s => s ≠ «joseph»,?_,fun h => h «joseph» rfl⟩
  intro w s k
  rcases k with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

end Talmud.OutsideTestimony
