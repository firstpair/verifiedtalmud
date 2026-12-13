import VerifiedTalmud.Catalog

namespace Talmud.InspectionLead
open Catalog

/- SOURCE: Pesachim 96a:8–10.
MODELING: Only the four-day inspection comparison, on an unbounded day axis without month wrap. The catalog label supplies a bracketed first name. The cited teaching itself says Ben Bag Bag only. -/

def lead (source : Person) (exam due : Nat) :=
  source = «yochanan-ben-bag-bag» ∧ exam + 4 = due

theorem possible (d : Nat) :
    (∃ e, lead «yochanan-ben-bag-bag» e d) ↔ 4 ≤ d := by
  constructor
  · rintro ⟨e,_,a⟩
    omega
  · intro h
    exact ⟨d-4,rfl,by omega⟩

theorem transfer (a b c d : Nat) (h : lead «yochanan-ben-bag-bag» a b)
    (j : lead «yochanan-ben-bag-bag» c d) (offset : Nat) :
    b + offset = d ↔ a + offset = c := by
  unfold lead at *
  omega

theorem fourteenth (day : Nat) :
    lead «yochanan-ben-bag-bag» day 14 ↔ day = 10 := by
  simp [lead]

theorem distinct {a b c d : Nat} (h : lead «yochanan-ben-bag-bag» a b)
    (j : lead «yochanan-ben-bag-bag» c d) (ne : b ≠ d) : a ≠ c := by
  intro e
  have := (transfer a b c d h j 0).mpr (by simpa using e)
  exact ne (by simpa using this)

end Talmud.InspectionLead
