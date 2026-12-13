import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 17b:5. Ketina adduces the divided vessel. Kahana replies that indentations make its case special. Compare the widened line at 17b:3.
MODEL: Keep exact human division in general separate from the uneven vessel. Formalize a second counterexample using an uncertainty band around a midpoint.
-/
namespace Talmud.PrecisionEvidence
open Catalog

def vessel (report : Person) (regular irregular : Prop) :=
  report = «rav-ketina» ∧ ¬ irregular ∧ (irregular → regular)

theorem needBridge (r i : Prop) (obs : vessel «rav-ketina» r i) :
    ¬ r ↔ (r → i) := by
  unfold vessel at obs
  grind

theorem uneven : ∃ r i, vessel «rav-ketina» r i ∧ r := by
  exact ⟨True,False,by simp [vessel]⟩

def enclosed (center margin actual : Nat) :=
  center ≤ actual + margin ∧ actual ≤ center + margin

theorem redBand (c a m x : Nat) (h : enclosed c m a) :
    (c+m < x → a < x) ∧ (x+m < c → x < a) := by
  unfold enclosed at h
  omega

theorem notExact (c : Nat) : enclosed c 1 (c+1) ∧ c ≠ c+1 := by
  unfold enclosed
  omega

end Talmud.PrecisionEvidence
