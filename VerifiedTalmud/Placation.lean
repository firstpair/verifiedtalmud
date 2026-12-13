import VerifiedTalmud.Catalog

namespace Talmud.Placation
open Catalog

/- SOURCE: Jerusalem Yoma 8:7:1,4.
MODELING: A failed necessary condition precludes a conclusion.
Satisfying it does not entail atonement. Separately compare the
fractional stages of the two final cases in Eleazar’s answer to Mattia
using a six-part scale and the amounts described before the last stage. -/

def condition (sage : Person) (interpersonal appeased atoned : Prop) :=
  sage = «rabbi-elazar-b-azaryah» ∧ (atoned → interpersonal → appeased)

theorem possible (i p : Prop) :
    (∃ a, a ∧ condition «rabbi-elazar-b-azaryah» i p a) ↔ (i → p) := by
  constructor
  · rintro ⟨a,h,_,k⟩
    exact k h
  · exact fun h => ⟨True,trivial,rfl,fun _ => h⟩

theorem independent {I : Type} (personal reconciled : I → Prop) :
    (∃ outcomes : I → Prop, (∀ i, outcomes i) ∧
      ∀ i, condition «rabbi-elazar-b-azaryah» (personal i) (reconciled i) (outcomes i)) ↔
      ∀ i, personal i → reconciled i := by
  constructor
  · rintro ⟨_,all,k⟩ i
    exact (k i).2 (all i)
  · exact fun h => ⟨fun _ => True,fun _ => trivial,fun i => ⟨rfl,fun _ => h i⟩⟩

theorem noSufficiency (i : Prop) :
    ¬ ∀ a, condition «rabbi-elazar-b-azaryah» i True a → a := by
  exact fun k => k False ⟨rfl,fun _ _ => trivial⟩

inductive Case where | halves | thirds deriving DecidableEq

def beforeLast (asker teacher : Person) (kind : Case) (units scale : Nat) :=
  asker = «rabbi-mattia-b-heresh» ∧ teacher = «rabbi-elazar-b-azaryah» ∧ 0 < scale ∧
  match kind with
  | .halves => units = scale
  | .thirds => 3*units = 2*scale

theorem separate (scale n : Nat) :
    ¬ (beforeLast «rabbi-mattia-b-heresh» «rabbi-elazar-b-azaryah» .halves n scale ∧
       beforeLast «rabbi-mattia-b-heresh» «rabbi-elazar-b-azaryah» .thirds n scale) := by
  simp [beforeLast]
  omega

theorem remaining (scale n : Nat)
    (h : beforeLast «rabbi-mattia-b-heresh» «rabbi-elazar-b-azaryah» .thirds n scale) :
    3*(scale-n) = scale ∧ n < scale := by
  simp [beforeLast] at h
  omega

theorem jointUnits (scale : Nat) (h : 0 < scale) :
    (∃ half third, half+half = scale ∧
      beforeLast «rabbi-mattia-b-heresh» «rabbi-elazar-b-azaryah» .thirds
        (third+third) scale) ↔ 6 ∣ scale := by
  constructor
  · rintro ⟨x,y,e,k⟩
    simp [beforeLast] at k
    omega
  · rintro ⟨d,rfl⟩
    exact ⟨3*d,2*d,by omega,by simp [beforeLast]; omega⟩

end Talmud.Placation
