import VerifiedTalmud.Catalog

namespace Talmud.WitnessDates
open Catalog

/- SOURCE: Jerusalem Makkot 1:3:2.
MODELING: Analyze only the evidence about presence on two dates in
the question to Zeira. Assume a witness cannot be in Lod and another
city on the same date at the relevant time. No decision about any
person’s liability or credibility is modeled. The key for Abun bar
Hiyya follows the English name. The Hebrew spells it בון בר חייה. -/

def challenge (via recipient : Person) (day : Nat) :=
  via = «rebbi-abun-b-rebbi-hiyya» ∧ recipient = «rav-zera» ∧
    (day = 5 ∨ day = 10)

def covered (via recipient : Person) (dates : Nat → Prop) :=
  ∀ d, dates d → challenge via recipient d

theorem possibilities (d : Nat) :
    (∃ possible, possible d ∧ covered «rebbi-abun-b-rebbi-hiyya» «rav-zera» possible) ↔
      d = 5 ∨ d = 10 := by
  constructor
  · rintro ⟨_,h,k⟩
    exact (k _ h).2.2
  · exact fun h => ⟨fun x => x = d,rfl,by rintro _ rfl; exact ⟨rfl,rfl,h⟩⟩

theorem interval (first last : Nat) (h : first ≤ last) :
    covered «rebbi-abun-b-rebbi-hiyya» «rav-zera» (fun d => first ≤ d ∧ d ≤ last) ↔
      first = last ∧ (first = 5 ∨ first = 10) := by
  constructor
  · intro k
    have a := k first
    have b := k (first+1)
    unfold challenge at a b
    omega
  · rintro ⟨e,k⟩ d p
    exact ⟨rfl,rfl,by omega⟩

theorem differentDays :
    ∃ atCaesarea : Nat → Prop, atCaesarea 5 ∧ ¬ atCaesarea 10 ∧
      ∀ d, challenge «rebbi-abun-b-rebbi-hiyya» «rav-zera» d →
        (atCaesarea d ↔ d ≠ 10) := by
  exact ⟨fun d => d = 5,rfl,by decide,fun d h => by unfold challenge at h; omega⟩

theorem unresolved :
    ¬ ∀ possible : Nat → Prop, possible 5 → possible 10 →
      covered «rebbi-abun-b-rebbi-hiyya» «rav-zera» possible := by
  intro h
  have k := h (fun _ => True) trivial trivial 6 trivial
  unfold challenge at k
  omega

end Talmud.WitnessDates
