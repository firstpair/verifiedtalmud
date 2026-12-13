import VerifiedTalmud.Catalog
import VerifiedTalmud.ExceptionalTexts
/-! Meilah 11b:1–10. Compare the replies in Keritot 6a:9–14.
Meilah first tries an extra companion to the ashes. Model the order
of proposed arguments, without identifying their underlying laws. -/
namespace Talmud.SuccessiveExceptions
open Catalog

open ExceptionalTexts

inductive Partner | goat | linen | calf deriving DecidableEq
open Partner
def usable (v : Option Person) (forbidden : Prop) : Partner → Prop
  | goat => forbidden
  | linen => v ≠ some «rabbi-dosa»
  | calf => True

def selected (v : Option Person) (forbidden : Prop) : Partner → Prop
  | goat => forbidden
  | linen => ¬ forbidden ∧ v ≠ some «rabbi-dosa»
  | calf => ¬ forbidden ∧ v = some «rabbi-dosa»

theorem unique (v : Option Person) (f : Prop) :
    ∃ i, selected v f i ∧ usable v f i ∧ ∀ j, selected v f j → i = j := by
  by_cases h : f
  · exact ⟨goat,h,h,fun j => by cases j <;> simp [selected,h]⟩
  by_cases b : v = some «rabbi-dosa»
  · exact ⟨calf,⟨h,b⟩,trivial,fun j => by cases j <;> simp [selected,h,b]⟩
  · exact ⟨linen,⟨h,b⟩,b,fun j => by cases j <;> simp [selected,h,b]⟩

theorem final_pair (f : Prop) :
    selected (some «rabbi-dosa») f calf ↔ ¬ f := by simp [selected]

theorem switch (f : Prop) :
    (∃ i, selected none f i ∧ selected (some «rabbi-dosa») f i) ↔ f := by
  constructor
  · rintro ⟨i,a,b⟩; cases i <;> simp_all [selected]
  · intro a; exact ⟨goat,a,a⟩

theorem universal (i : Partner) : (∀ f, usable (some «rabbi-dosa») f i) ↔ i = calf := by
  cases i <;> simp [usable]; exact ⟨False,id⟩

def shared : Item → Option Partner
  | .ashes => none
  | .garments => some linen
  | .heifer => some calf

theorem compare (v : Option Person) (i : Item) :
    pair v i ↔ ∃ p, shared i = some p ∧ usable v False p := by
  cases i <;> simp [shared,usable,pair,retained]

theorem recover (i : Item) :
    (∃ p, shared i = some p ∧ selected (some «rabbi-dosa») False p) ↔ pair (some «rabbi-dosa») i := by
  rw [replacement]; cases i <;> simp [selected,shared]

def answer (v : Option Person) (f g l : Prop) :=
  ∃ i, usable v f i ∧ (¬ g ∨ (i = calf ∧ l))

theorem parallel (f g l : Prop) :
    answer (some «rabbi-dosa») f g l ↔ blocked (some «rabbi-dosa») g l := by
  rw [why]
  constructor
  · rintro ⟨_,_,a|⟨_,b⟩⟩; exact Or.inl a; exact Or.inr b
  · intro h; exact ⟨calf,trivial,by simpa using h⟩

theorem text_needed (f l : Prop) : (∀ g, answer (some «rabbi-dosa») f g l) ↔ l := by
  simp only [parallel,essential]

end Talmud.SuccessiveExceptions
