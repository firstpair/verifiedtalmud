import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReaderVolume
open Catalog

/- SOURCE: Berakhot 45a:8–9.
MODELING: Ordinal volume levels with an upper capacity for the translator. Distinguish the one-sided bound from the proposed coordination by lowering the reader to match. Hebrew numbering includes the preceding chapter close. -/

def bound (p : Person) (reader translator : Nat) :=
  p = «rabbi-shimon-b-pazzi» ∧ translator ≤ reader
def matched (initial capacity final : Nat) :=
  final ≤ initial ∧ final ≤ capacity

def attribution8 : List String := ["אמר", "ר'", "שמעון", "בן", "פזי", "מנין", "שאין", "המתרגם", "רשאי", "להגביה", "קולו", "יותר", "מן", "הקורא", "שנאמר", "(שמות", "יט,", "יט)", "משה", "ידבר", "והאלהים", "יעננו", "בקול", "שאין", "תלמוד", "לומר", "בקול", "ומה", "תלמוד", "לומר", "בקול", "בקולו", "של", "משה"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution8.drop 18).take 2 = ["משה", "ידבר"]) else
  false

theorem ceiling (r c t : Nat) :
    (participant «moses» = true) ∧
    ((bound «rabbi-shimon-b-pazzi» r t ∧ t ≤ c) ↔ t ≤ min r c) := by
  refine ⟨by decide, ?_⟩
  simp [bound]
  <;> omega

theorem optimum (r c : Nat) :
    (participant «moses» = true) ∧
    (bound «rabbi-shimon-b-pazzi» r (min r c) ∧ matched r c (min r c) ∧
      ∀ v, matched r c v → v ≤ min r c) := by
  refine ⟨by decide, ?_⟩
  simp [bound,matched]
  <;> grind

theorem shortfall (r c : Nat) :
    (participant «moses» = true) ∧
    (r - min r c = r-c ∧ (min r c < r ↔ c < r)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem oneSided (r : Nat) :
    (participant «moses» = true) ∧
    ((∃ t, bound «rabbi-shimon-b-pazzi» r t ∧ t ≠ r) ↔ 0 < r) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨t,h,n⟩
    have k := h.2
    omega
  · exact fun pos => ⟨0,⟨rfl,Nat.zero_le _⟩,Nat.ne_of_lt pos⟩

end Talmud.ReaderVolume
