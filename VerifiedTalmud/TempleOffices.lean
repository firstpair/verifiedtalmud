import VerifiedTalmud.Catalog

namespace Talmud.TempleOffices
open Catalog

/- SOURCE: Pesachim 57a:8.
MODELING: Abba Shaul ben Batnit transmits the complaint about offices concentrated within families. Represent the high priestly, treasury and oversight connections by predicates on house labels. Each may hold in more than one house. Test what evidence suffices for common membership. -/

def concentrated (via : Person) (high treasury oversight : Nat → Prop) :=
  via=«abba-shaul-b-botnit» ∧ ∃ h, high h ∧ treasury h ∧ oversight h

theorem common (a b c : Nat → Prop) (unique : ∀ i j, a i → a j → i=j) :
    concentrated «abba-shaul-b-botnit» a b c ↔
      (∃ i, a i ∧ b i) ∧ (∃ j, a j ∧ c j) := by
  constructor
  · rintro ⟨_,h,x,y,z⟩
    exact ⟨⟨h,x,y⟩,⟨h,x,z⟩⟩
  · rintro ⟨⟨i,x,y⟩,⟨j,w,z⟩⟩
    have e := unique i j x w
    subst j
    exact ⟨rfl,i,x,y,z⟩

theorem pairwiseInsufficient :
    ∃ a b c : Nat → Prop, (∃ i, a i ∧ b i) ∧ (∃ j, a j ∧ c j) ∧
      (∃ k, b k ∧ c k) ∧ ¬concentrated «abba-shaul-b-botnit» a b c := by
  refine ⟨fun i => i=0 ∨ i=1, fun i => i=1 ∨ i=2, fun i => i=0 ∨ i=2,
    ⟨1,by simp⟩,⟨0,by simp⟩,⟨2,by simp⟩,?_⟩
  rintro ⟨_,n,x,y,z⟩
  omega

theorem inherited (a b c d : Nat → Prop) (h : ∀ i, c i → d i)
    (e : concentrated «abba-shaul-b-botnit» a b c) :
    concentrated «abba-shaul-b-botnit» a b d := by
  obtain ⟨v,i,x,y,z⟩ := e
  exact ⟨v,i,x,y,h i z⟩

end Talmud.TempleOffices
