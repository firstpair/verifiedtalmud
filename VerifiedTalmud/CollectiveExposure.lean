import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Gittin 7:4:7. MODELING A concern over any one of many contributors is distinct from a single-person concern. Sets represent possibilities, not frequencies. No probability is asserted. -/
namespace Talmud.CollectiveExposure
open Catalog

def concern (p : Person) (members affected : Nat → Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ ∃ i, members i ∧ affected i
theorem single (i : Nat) (a : Nat → Prop) : concern «rabbi-yehudah-b-ilai» (· = i) a ↔ a i := by simp [concern]
theorem expand (m n a : Nat → Prop) (includeAll : ∀ i, m i → n i)
    (h : concern «rabbi-yehudah-b-ilai» m a) : concern «rabbi-yehudah-b-ilai» n a := by
  obtain ⟨_,i,mem,k⟩ := h
  exact ⟨rfl,i,includeAll i mem,k⟩
theorem difference (i : Nat) (m : Nat → Prop) :
    (∃ a, concern «rabbi-yehudah-b-ilai» m a ∧ ¬concern «rabbi-yehudah-b-ilai» (· = i) a) ↔ ∃ j, m j ∧ j ≠ i := by
  constructor
  · rintro ⟨a,⟨_,j,mem,yes⟩,no⟩
    exact ⟨j,mem,fun e => no ⟨rfl,j,e,yes⟩⟩
  · rintro ⟨j,mem,d⟩
    exact ⟨(· = j),⟨rfl,j,mem,rfl⟩,fun h => d ((single i _).mp h).symm⟩

end Talmud.CollectiveExposure
