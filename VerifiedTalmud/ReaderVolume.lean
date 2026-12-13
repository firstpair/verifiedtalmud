import VerifiedTalmud.Catalog

namespace Talmud.ReaderVolume
open Catalog

/- SOURCE: Berakhot 45a:8–9.
MODELING: Ordinal volume levels with an upper capacity for the translator. Distinguish the one-sided bound from the proposed coordination by lowering the reader to match. Hebrew numbering includes the preceding chapter close. -/

def bound (p : Person) (reader translator : Nat) :=
  p = «rabbi-shimon-b-pazzi» ∧ translator ≤ reader
def matched (initial capacity final : Nat) :=
  final ≤ initial ∧ final ≤ capacity

theorem ceiling (r c t : Nat) :
    (bound «rabbi-shimon-b-pazzi» r t ∧ t ≤ c) ↔ t ≤ min r c := by
  simp [bound]
  <;> omega

theorem optimum (r c : Nat) :
    bound «rabbi-shimon-b-pazzi» r (min r c) ∧ matched r c (min r c) ∧
      ∀ v, matched r c v → v ≤ min r c := by
  simp [bound,matched]
  <;> grind

theorem shortfall (r c : Nat) :
    r - min r c = r-c ∧ (min r c < r ↔ c < r) := by
  omega

theorem oneSided (r : Nat) :
    (∃ t, bound «rabbi-shimon-b-pazzi» r t ∧ t ≠ r) ↔ 0 < r := by
  constructor
  · rintro ⟨t,h,n⟩
    have k := h.2
    omega
  · exact fun pos => ⟨0,⟨rfl,Nat.zero_le _⟩,Nat.ne_of_lt pos⟩

end Talmud.ReaderVolume
