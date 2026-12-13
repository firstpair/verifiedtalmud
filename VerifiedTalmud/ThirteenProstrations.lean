import VerifiedTalmud.Catalog

namespace Talmud.ThirteenProstrations
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:2:1–2.
MODELING: Treat the two proposed correspondences as one-for-one. The local spelling Abba Yose ben Ḥanin is mapped to the Mishnaic Abba Yosei ben Hanan. No reconstruction of physical locations. -/

def gateAccount (p : Person) (gates bows : Nat) :=
  p = «abba-yosei-b-hanan» ∧ gates = 4+4+3+2 ∧ bows = gates
def repairAccount (gates bows : Nat) := gates = 7 ∧ bows = 13

theorem excess (g n : Nat) (h : gateAccount «abba-yosei-b-hanan» g n) :
    7 < n ∧ n - 7 = 6 := by
  unfold gateAccount at h
  omega

theorem recoverWest (g n west : Nat) (h : gateAccount «abba-yosei-b-hanan» g n) :
    4+4+3+west = n ↔ west = 2 := by
  unfold gateAccount at h
  omega

theorem alternatives (n : Nat) :
    (∃ g, gateAccount «abba-yosei-b-hanan» g n) ↔ (∃ g, repairAccount g n) := by
  constructor
  · rintro ⟨_,_,e,rfl⟩
    exact ⟨7,rfl,e⟩
  · rintro ⟨_,_,rfl⟩
    exact ⟨13,rfl,rfl,rfl⟩

theorem noDecoder :
    ¬ ∃ f : Nat → Nat, ∀ g n,
      (gateAccount «abba-yosei-b-hanan» g n ∨ repairAccount g n) → f n = g := by
  rintro ⟨f,h⟩
  have a := h 13 13 (Or.inl ⟨rfl,rfl,rfl⟩)
  have b := h 7 13 (Or.inr ⟨rfl,rfl⟩)
  omega

end Talmud.ThirteenProstrations
