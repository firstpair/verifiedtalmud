import VerifiedTalmud.Catalog
/-! Yevamot 65b:17–18. SOURCE: two names followed by one ... and one ...
MODEL: the two markers are textual designations only. Preserve both assignments
without a convention identifying the first name with the first description. -/
namespace Talmud.UnnamedTwin
open Catalog

inductive Marker where | endNine | startSeven deriving DecidableEq
open Marker

def family (mother son : Person) := mother = «judith» ∧ (son = «yehudah-b-hiyya» ∨ son = «hizkiyah-b-hiyya»)
def fits (f : Person → Marker) := f «yehudah-b-hiyya» ≠ f «hizkiyah-b-hiyya»

theorem roles (p : Person) (h : family «judith» p) : p = «yehudah-b-hiyya» ∨ p = «hizkiyah-b-hiyya» := h.2

theorem exchange (f : Person → Marker) (hf : fits f) :
    f «yehudah-b-hiyya» = endNine ↔ f «hizkiyah-b-hiyya» = startSeven := by
  unfold fits at hf
  cases a : f «yehudah-b-hiyya» <;> cases b : f «hizkiyah-b-hiyya» <;> simp_all

theorem different (f : Person → Marker) (hf : fits f) (p q : Person)
    (hp : family «judith» p) (hq : family «judith» q) (hne : p ≠ q) : f p ≠ f q := by
  rcases roles _ hp with rfl|rfl <;> rcases roles _ hq with rfl|rfl
  · exact False.elim (hne rfl)
  · exact hf
  · exact Ne.symm hf
  · exact False.elim (hne rfl)

theorem undecided (m : Marker) : ∃ f, fits f ∧ f «yehudah-b-hiyya» = m := by
  let other := match m with | endNine => startSeven | startSeven => endNine
  have h : «hizkiyah-b-hiyya» ≠ «yehudah-b-hiyya» := by decide
  refine ⟨fun p => if p = «yehudah-b-hiyya» then m else other, ?_, by simp⟩
  cases m <;> simp [fits, h, other]

end Talmud.UnnamedTwin
