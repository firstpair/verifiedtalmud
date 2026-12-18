import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MerchantError
open Catalog
set_option autoImplicit false

def tolerated (p : Person) (e v : Nat) := p=«rav-zera» ∧ (6*e≤v)

def attribution18 : List String := ["וטעותן", "עד", "כמה", "א\"ר", "יונה", "א\"ר", "זירא", "עד", "שתות", "כגדול"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((attribution18.drop 4).take 1 = ["יונה"]) else
  false

theorem maximum (e v : Nat) : (participant «rabbi-yonah» = true) ∧
    ((tolerated «rav-zera» e v ∧ ¬tolerated «rav-zera» (e+1) v) ↔ e=v/6) := by
  refine ⟨by decide, ?_⟩
  unfold tolerated at *
  grind

theorem combine (e v f w : Nat) (x : tolerated «rav-zera» e v) (y : tolerated «rav-zera» f w) : (participant «rabbi-yonah» = true) ∧
    (tolerated «rav-zera» (e+f) (v+w) ∧ (6*(e+f)=v+w ↔ 6*e=v ∧ 6*f=w)) := by
  refine ⟨by decide, ?_⟩
  unfold tolerated at *
  grind

end Talmud.MerchantError
