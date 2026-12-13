import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 46b:9. Yohanan and Shimon ben Lakish differ on inheritance.
MODEL: Use the twin sequence explained by the reader, with first forehead, competing birth and later completion. Strict priority only.
-/
namespace Talmud.ForeheadPriority
open Catalog

def prior (v : Person) (forehead complete other : Nat) :=
  (if v=«rabbi-yochanan-b-napacha» then forehead else complete)<other

theorem interval (f c x : Nat) :
    (prior «rabbi-yochanan-b-napacha» f c x ∧ ¬prior «rabbi-shimon-b-lakish» f c x) ↔
    f<x ∧ x≤c := by
  simp [prior,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

theorem distinctEvents (f c : Nat) :
    (∃ x, x≠c ∧ prior «rabbi-yochanan-b-napacha» f c x ∧ ¬ prior «rabbi-shimon-b-lakish» f c x)
    ↔ f+2≤c := by
  simp only [interval]
  constructor
  · rintro ⟨x,_,_,_⟩; omega
  · intro h; exact ⟨f+1,by omega,by omega,by omega⟩

end Talmud.ForeheadPriority
