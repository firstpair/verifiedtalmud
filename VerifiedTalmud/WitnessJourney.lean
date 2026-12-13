import VerifiedTalmud.Catalog

namespace Talmud.WitnessJourney
open Catalog

/- SOURCE: Jerusalem Rosh Hashanah 1:8:1,4.
MODELING: Model the journey raised by Yaakov bar Sosai by two
successive time budgets. No travel speed is fixed. Distinguish
the reply based on mutual dependence from the later reply based
on retroactive sanctification. -/

def journey (asker : Person) (night day duration : Nat) :=
  asker = «rebbi-jacob-b-sosai» ∧ duration ≤ night+day

theorem split (n d t : Nat) :
    journey «rebbi-jacob-b-sosai» n d t ↔
      ∃ a b, a ≤ n ∧ b ≤ d ∧ a+b = t := by
  constructor
  · intro k
    unfold journey at k
    exact ⟨min n t,t-min n t,by omega⟩
  · rintro ⟨a,b,k⟩
    exact ⟨rfl,by omega⟩

theorem bothNeeded (n d t : Nat) :
    ((∃ a b, a ≤ n ∧ b ≤ d ∧ a+b = t) ∧
      (∀ a b, a ≤ n → b ≤ d → a+b = t → 0 < a ∧ 0 < b)) ↔
      journey «rebbi-jacob-b-sosai» n d t ∧ max n d < t := by
  rw [split]
  constructor
  · rintro ⟨a0,k⟩
    refine ⟨a0,?_⟩
    have a := k 0 t
    have b := k t 0
    omega
  · rintro ⟨e,h⟩
    exact ⟨e,fun _ _ _ _ _ => by omega⟩

theorem minimumNight (n d t : Nat) (h : journey «rebbi-jacob-b-sosai» n d t) :
    (∃ b, b ≤ d ∧ (t-d)+b = t) ∧ (t-d ≤ n) ∧
      ∀ a b, b ≤ d → a+b = t → t-d ≤ a := by
  unfold journey at h
  exact ⟨⟨min t d,by omega⟩,by omega,fun _ _ _ _ => by omega⟩

def retrospective (speaker : Person) (retro unified : Prop) :=
  speaker = «rebbi-yose-b-rebbu-abun» ∧ (retro → unified)

theorem jointReply (depend retro : Prop) :
    (∀ u, (depend → u) → retrospective «rebbi-yose-b-rebbu-abun» retro u → u) ↔
      depend ∨ retro := by
  constructor
  · exact fun h => h _ Or.inl ⟨rfl,Or.inr⟩
  · rintro (a|b) _ k r
    · exact k a
    · exact r.2 b

end Talmud.WitnessJourney
