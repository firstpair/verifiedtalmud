import VerifiedTalmud.Catalog

namespace Talmud.PorterBalance
open Catalog

/- SOURCE: Jerusalem Berakhot 2:5:1–4.
MODELING: The key rabbi-yonatan records only the unqualified Hebrew
name יונתן in this passage. The English witness reads Johanan.
Take four kav exactly and measure the two shares as integer ticks.
This is a model of the text’s stated ratio, not physical balance.
The exception is for standing prayer. The earlier restriction concerns
starting the Shema during loading or unloading. -/

def splitLoad (source : Person) (ticks back front : Nat) :=
  source = «rabbi-yonatan» ∧ 0 < ticks ∧
  back + front = 4*ticks ∧ back = 2*front

theorem attainable (ticks : Nat) :
    (∃ back front, splitLoad «rabbi-yonatan» ticks back front) ↔
      0 < ticks ∧ 3 ∣ ticks := by
  constructor
  · rintro ⟨b,f,h⟩
    unfold splitLoad at h
    omega
  · rintro ⟨pos,d,rfl⟩
    exact ⟨8*d,4*d,rfl,pos,by omega,by omega⟩

theorem uniqueShares (ticks b f x y : Nat)
    (u : splitLoad «rabbi-yonatan» ticks b f)
    (v : splitLoad «rabbi-yonatan» ticks x y) : b = x ∧ f = y := by
  unfold splitLoad at *
  omega

theorem normalize (d b f : Nat) (h : 0 < d) :
    splitLoad «rabbi-yonatan» (3*d) b f ↔ b = 8*d ∧ f = 4*d := by
  simp [splitLoad]
  omega

theorem pool (t b f s x y : Nat)
    (u : splitLoad «rabbi-yonatan» t b f)
    (v : splitLoad «rabbi-yonatan» s x y) :
    splitLoad «rabbi-yonatan» (t+s) (b+x) (f+y) := by
  unfold splitLoad at *
  exact ⟨rfl,by omega,by omega,by omega⟩

theorem disturbance (t b f shift : Nat)
    (h : splitLoad «rabbi-yonatan» t b f) (valid : shift ≤ b) :
    splitLoad «rabbi-yonatan» t (b-shift) (f+shift) ↔ shift = 0 := by
  constructor
  · intro k
    unfold splitLoad at *
    omega
  · rintro rfl
    simpa using h

def startShema (loading unloading : Prop) := ¬ loading ∧ ¬ unloading

theorem independent (t : Nat) (h : 0 < t) :
    (∃ b f, b+f = 4*t ∧ startShema False False ∧
      ¬ splitLoad «rabbi-yonatan» t b f) ∧
    ((∃ b f, splitLoad «rabbi-yonatan» t b f ∧ ¬ startShema True False) ↔
       3 ∣ t) := by
  constructor
  · exact ⟨4*t,0,by omega,⟨id,id⟩,fun p => by unfold splitLoad at p; omega⟩
  · constructor
    · rintro ⟨b,f,p,_⟩
      exact ((attainable t).mp ⟨b,f,p⟩).2
    · intro d
      obtain ⟨b,f,k⟩ := (attainable t).mpr ⟨h,d⟩
      exact ⟨b,f,k,fun q => q.1 trivial⟩

inductive Tree where | olive | fig | other

def workerException (a b : Person) (owner : Prop) (tree : Tree) :=
  a = «rabbi-abba» ∧ b = «rabbi-simon» ∧ ¬ owner ∧ tree ≠ .other

theorem noTreeAlone :
    ¬ ∃ treeRule : Tree → Prop, ∀ tree owner,
      treeRule tree ↔ workerException «rabbi-abba» «rabbi-simon» owner tree := by
  rintro ⟨_,h⟩
  have e := (h .olive False).mpr ⟨rfl,rfl,id,by intro k; cases k⟩
  exact ((h .olive True).mp e).2.2.1 trivial

end Talmud.PorterBalance
