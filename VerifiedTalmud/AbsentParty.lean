import VerifiedTalmud.Catalog

namespace Talmud.AbsentParty
open Catalog

/- SOURCE: Jerusalem Sanhedrin 3:9:22–24.
MODELING: Separate three issues: successive witness appearances,
the absence of a party, and the effect of a later objection.
Read the three unanswered summonses as sufficient rather than
necessary. Sabbatai is the attribution spelled שבתי in this passage. -/

def sequence (sage : Person) (first second : Nat) :=
  sage = «rabbi-natan-habavli» ∧ first ≤ second

theorem distinctSessions (i j : Nat) :
    (sequence «rabbi-natan-habavli» i j ∧ ¬ i = j) ↔ i < j := by
  simp [sequence]
  omega

def summons (sage : Person) (missed : Nat) (mayProceed : Prop) :=
  sage = «rabbi-yehoshua-b-levi» ∧ (3 ≤ missed → mayProceed)

theorem sufficient (n : Nat) :
    (∀ p, summons «rabbi-yehoshua-b-levi» n p → p) ↔ 3 ≤ n := by
  exact ⟨fun h => h (3 ≤ n) ⟨rfl,id⟩,fun k _ h => h.2 k⟩

def absence (sage : Person) (proceed object review : Prop) :=
  sage = «rebbi-sabbatai» ∧ proceed ∧ (object → review)

theorem appeal (n : Nat) (object review : Prop) :
    (∃ p, summons «rabbi-yehoshua-b-levi» n p ∧
      absence «rebbi-sabbatai» p object review) ↔ (object → review) := by
  exact ⟨fun ⟨_,_,h⟩ => h.2.2,fun h =>
    ⟨True,⟨rfl,fun _ => trivial⟩,⟨rfl,trivial,h⟩⟩⟩

theorem recoverAppeal (n : Nat) (object : Prop) :
    (∀ p review, summons «rabbi-yehoshua-b-levi» n p →
      absence «rebbi-sabbatai» p object review → review) ↔ object := by
  constructor
  · intro k
    exact k True object ⟨rfl,fun _ => trivial⟩ ⟨rfl,trivial,id⟩
  · exact fun o _ _ _ h => h.2.2 o

def incident (party : Person) (present ruledAgainst : Prop) :=
  party = «rabbi-yirmeyah» ∧ ¬ present ∧ ruledAgainst

theorem adverseDoesNotSettle (n : Nat) (object review : Prop) :
    (∃ p present adverse, summons «rabbi-yehoshua-b-levi» n p ∧
      incident «rabbi-yirmeyah» present adverse ∧
      absence «rebbi-sabbatai» p object review ∧ ¬ present ∧ adverse) ↔
      (object → review) := by
  constructor
  · rintro ⟨_,_,_,_,_,h,_⟩
    exact h.2.2
  · intro h
    obtain ⟨p,a,b⟩ := (appeal n object review).mpr h
    exact ⟨p,False,True,a,⟨rfl,id,trivial⟩,b,id,trivial⟩

theorem scheduling (firstOpen firstClose secondOpen secondClose : Nat)
    (a : firstOpen ≤ firstClose) (b : secondOpen ≤ secondClose) :
    ((∃ i j, firstOpen ≤ i ∧ i ≤ firstClose ∧ secondOpen ≤ j ∧ j ≤ secondClose ∧
      sequence «rabbi-natan-habavli» i j) ∧
     ¬ ∃ t, firstOpen ≤ t ∧ t ≤ firstClose ∧ secondOpen ≤ t ∧ t ≤ secondClose) ↔
      firstClose < secondOpen := by
  constructor
  · rintro ⟨⟨i,j,k⟩,h⟩
    have gap : ¬ (firstOpen ≤ max firstOpen secondOpen ∧
      max firstOpen secondOpen ≤ firstClose ∧
      secondOpen ≤ max firstOpen secondOpen ∧ max firstOpen secondOpen ≤ secondClose) :=
      fun overlap => h ⟨_,overlap⟩
    unfold sequence at k
    omega
  · intro h
    exact ⟨⟨firstOpen,secondOpen,by omega,a,by omega,b,⟨rfl,by omega⟩⟩,
      fun ⟨t,g⟩ => by omega⟩

end Talmud.AbsentParty
