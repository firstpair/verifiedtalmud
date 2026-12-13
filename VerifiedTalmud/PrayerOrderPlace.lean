import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:4:3,10.
MODEL: Relative order of two verses and the prayer. Model locations by
two visits, assuming the same dedicated synagogue and independently
designated places within it.
-/

namespace Talmud.PrayerOrderPlace
open Catalog

def around (reporter teacher : Person) (lips prayer words : Nat) : Prop :=
  reporter = «rebbi-yose-the-sidonian» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  lips < prayer ∧ prayer < words

def beforeBoth (speaker : Person) (lips prayer words : Nat) : Prop :=
  speaker = «rabbi-yudan» ∧ lips < prayer ∧ words < prayer

theorem movePrayer (l w : Nat) :
    (∃ p, around «rebbi-yose-the-sidonian» «rabbi-yochanan-b-napacha» l p w) ↔
    l + 1 < w := by
  constructor
  · rintro ⟨p,_,_,_,_⟩
    omega
  · intro h
    exact ⟨l+1,rfl,rfl,by omega,h⟩

theorem onlyVerse (l p w : Nat) (h : around «rebbi-yose-the-sidonian» «rabbi-yochanan-b-napacha» l p w) :
    (∃ v, beforeBoth «rabbi-yudan» l p v) ∧ ¬ ∃ v, beforeBoth «rabbi-yudan» v p w := by
  unfold around at h
  exact ⟨⟨l,rfl,h.2.2.1,h.2.2.1⟩,fun ⟨_,_,_,_⟩ => by omega⟩

theorem orderGap (l p w q : Nat)
    (h : around «rebbi-yose-the-sidonian» «rabbi-yochanan-b-napacha» l p w)
    (k : beforeBoth «rabbi-yudan» l q w) : p+2 ≤ q := by
  unfold around at h
  unfold beforeBoth at k
  omega

def designated (speaker : Person) (size a b : Nat) : Prop :=
  speaker = «rabbi-yochanan-b-napacha» ∧ a < size ∧ b < size

def fixed (speaker : Person) (a b : Nat) : Prop :=
  speaker = «rebbi-tanhum-b-hanina» ∧ ∃ seat, a = seat ∧ b = seat

theorem freedom (n : Nat) :
    (∃ a b, designated «rabbi-yochanan-b-napacha» n a b ∧
      ¬ fixed «rebbi-tanhum-b-hanina» a b) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨a,b,⟨_,_,_⟩,e⟩
    have : a ≠ b := fun eq => e ⟨rfl,b,eq,rfl⟩
    omega
  · intro h
    exact ⟨0,1,⟨rfl,by omega,by omega⟩,by simp [fixed]⟩

theorem consistent (a b c : Nat)
    (h : fixed «rebbi-tanhum-b-hanina» a b)
    (k : fixed «rebbi-tanhum-b-hanina» b c) :
    ∃ seat, a = seat ∧ b = seat ∧ c = seat := by
  rcases h with ⟨_,x,rfl,rfl⟩
  rcases k with ⟨_,y,rfl,rfl⟩
  exact ⟨_,rfl,rfl,rfl⟩

end Talmud.PrayerOrderPlace
