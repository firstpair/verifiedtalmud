import VerifiedTalmud.Catalog

namespace Talmud.ReturnedDeed
open Catalog

/- SOURCE: Jerusalem Ketubot 9:10:1,4.
MODELING: Separate Yudan's loan analogy from the inquiry about
an ongoing marriage settlement. A paid-off note is barred from fresh
same-day use. Lack of payment removes this objection only. -/

def objection (asker via authority : Person) (paid sameDay : Prop) :=
  asker = «rebbi-yudan-from-sicily» ∧ via = «rabbi-abahu» ∧
  authority = «rabbi-yochanan-b-napacha» ∧ paid ∧ sameDay

theorem separate (old newPaid same : Prop) :
    (objection «rebbi-yudan-from-sicily» «rabbi-abahu» «rabbi-yochanan-b-napacha» old same ∧
      ¬ objection «rebbi-yudan-from-sicily» «rabbi-abahu» «rabbi-yochanan-b-napacha» newPaid same)
      ↔ old ∧ same ∧ ¬ newPaid := by
  unfold objection
  grind

theorem dateInsufficient :
    ¬ ∃ f : Prop → Prop, ∀ paid same, f same ↔
      objection «rebbi-yudan-from-sicily» «rabbi-abahu» «rabbi-yochanan-b-napacha» paid same := by
  rintro ⟨_,h⟩
  have := (h True True).symm.trans (h False True)
  simp [objection] at this

def count (settlements divorces : Nat) := min settlements divorces

theorem double (s d : Nat) (hs : s ≤ 2) (hd : d ≤ 2) :
    count s d = 2 ↔ s = 2 ∧ d = 2 := by
  unfold count
  omega

def scope (includeTerms : Bool) (base extra : Nat) :=
  base + if includeTerms then extra else 0

theorem clauses (b e : Nat) :
    (∀ choice, scope choice b e = b) ↔ e = 0 := by
  constructor
  · intro h
    have := h true
    simp [scope] at this
    exact this
  · rintro rfl k
    simp [scope]

theorem ambiguous (total extra : Nat) :
    (∃ b c, 0 < b ∧ 0 < c ∧ scope true b extra = total ∧ scope false c extra = total) ↔
      extra < total := by
  constructor
  · rintro ⟨b,c,h⟩
    simp [scope] at h
    omega
  · intro h
    exact ⟨total-extra,total,by simp [scope]; omega⟩

end Talmud.ReturnedDeed
