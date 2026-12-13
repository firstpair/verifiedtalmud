import VerifiedTalmud.Catalog

namespace Talmud.TiltedLoss
open Catalog
set_option autoImplicit false

/- One price unit per volume unit, two separate events after tilting. -/
def due (p : Person) (whole taken broken spoiled : Nat) :=
  p = «rabbah-b-nachmani» ∧ taken ≤ whole ∧ broken = taken ∧ spoiled = whole

theorem extra (w t b s : Nat) (h : due «rabbah-b-nachmani» w t b s) :
    s-b = w-t ∧ (b < s ↔ t < w) := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  omega

theorem possible_pair (b s : Nat) :
    (∃ w t, due «rabbah-b-nachmani» w t b s) ↔ b ≤ s := by
  constructor
  · rintro ⟨w,t,_,h,rfl,rfl⟩
    exact h
  · exact fun h => ⟨s,b,rfl,h,rfl,rfl⟩

def lifted (p : Person) (support loss : Prop) (R : Prop → Prop → Prop) :=
  p = «shmuel-(amora)» ∧ support ∧ ¬loss ∧ R support loss

theorem no_generalization :
    ∃ R, lifted «shmuel-(amora)» True False R ∧
      (∀ s l, R s l ↔ s ∨ l) ∧ ¬R False False :=
  ⟨fun s l => s ∨ l,⟨rfl,trivial,id,.inl trivial⟩,fun _ _ => Iff.rfl,fun h => h.elim id id⟩

end Talmud.TiltedLoss
