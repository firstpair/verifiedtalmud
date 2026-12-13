import VerifiedTalmud.Catalog

namespace Talmud.OrchardMemory
open Catalog
set_option autoImplicit false

/-! A catalog key records the reading of a local name.
These witnesses do not settle the speaker's historical identity.
The ordinal scale below is a model of comparative language only. -/
inductive Passage where | here | closing | peah
def speaker : Passage → Person
  | .peah => «rabbi-yochanan-b-napacha»
  | _ => «rabbi-yonatan»

structure Fruit where
  ordinaryYoung : Nat
  peachYoung : Nat
  ordinaryOld : Nat
  peachOld : Nat

def memory (f : Fruit) := f.peachOld < f.ordinaryYoung
def grades (f : Fruit) := f.ordinaryYoung ≤ f.peachYoung ∧ f.ordinaryOld ≤ f.peachOld

theorem both_decline (f : Fruit) (h : memory f) (g : grades f) :
    f.peachOld < f.peachYoung ∧ f.ordinaryOld < f.ordinaryYoung := by
  exact ⟨Nat.lt_of_lt_of_le h g.1,Nat.lt_of_le_of_lt g.2 h⟩

theorem inference_limit (n : Nat) :
    ∃ f, memory f ∧ f.peachYoung ≤ f.peachOld ∧ f.ordinaryYoung ≤ f.ordinaryOld ∧
      f.ordinaryYoung = f.peachOld + n + 1 := by
  exact ⟨⟨n+1,0,n+1,0⟩,by simp [memory]⟩

theorem no_converse :
    ∃ f, grades f ∧ f.peachOld < f.peachYoung ∧
      f.ordinaryOld < f.ordinaryYoung ∧ ¬ memory f := by
  exact ⟨⟨2,5,1,4⟩,by simp [memory,grades]⟩

def attributes (p : Person) (w : Passage) (f : Fruit) := speaker w = p ∧ memory f

theorem common_reading (p : Person) (f : Fruit) :
    (attributes p .here f ∧ attributes p .closing f) ↔
    p = «rabbi-yonatan» ∧ memory f := by
  simp [attributes,speaker,eq_comm]

theorem rival (f : Fruit) :
    attributes «rabbi-yonatan» .here f ↔
    attributes «rabbi-yochanan-b-napacha» .peah f := by
  simp [attributes,speaker]

theorem not_identifiable (f : Fruit) (h : memory f) :
    ¬∃ name : Fruit → Person, ∀ w, memory f → attributes (name f) w f := by
  rintro ⟨name,k⟩
  have x := (k .here h).1
  have y := (k .peah h).1
  exact (by decide : «rabbi-yonatan» ≠ «rabbi-yochanan-b-napacha») (x.trans y.symm)

end Talmud.OrchardMemory
