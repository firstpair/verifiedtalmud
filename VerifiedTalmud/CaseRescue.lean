import VerifiedTalmud.Catalog

namespace Talmud.CaseRescue
open Catalog
set_option autoImplicit false

/- Compare two local disputes, using a common flag for an open passage.
   The point of comparison is the extension to an open passage. -/
def parallel (p : Person) (alley bridge : Prop → Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ alley True ∧ bridge True

theorem shared_extension (a b : Prop → Prop) (h : parallel «rabbi-yehudah-b-ilai» a b)
    (closed : a False ↔ b False) : ∀ through, a through ↔ b through := by
  intro t
  by_cases ht : t
  · rw [propext (iff_true_intro ht)]
    exact iff_of_true h.2.1 h.2.2
  · rw [propext (iff_false_intro ht)]
    exact closed

theorem limited_parallel :
    ∃ a b, parallel «rabbi-yehudah-b-ilai» a b ∧ a False ∧ ¬b False :=
  ⟨fun _ => True,fun t => t,⟨rfl,trivial,trivial⟩,trivial,id⟩

end Talmud.CaseRescue
