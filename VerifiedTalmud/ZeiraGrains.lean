import VerifiedTalmud.Tithes
import VerifiedTalmud.Catalog

namespace Talmud.ZeiraGrains
open Catalog
set_option autoImplicit false

open Tithes

/- The baraita supports Zeira's two-at-a-time barley case.
   Compare possible two-batch divisions with one fixed batch of two. -/
def pairFirst (speaker : Person) (g : Grain) (n : Nat) :=
  speaker = «rav-zera» ∧ 2 < n ∧ withinLimit g 2 ∧ withinLimit g (n-2)

def requiresSplit (g : Grain) (n : Nat) :=
  ∃ a b, 0 < a ∧ 0 < b ∧ a+b = n ∧ withinLimit g a ∧ withinLimit g b ∧
    ¬ withinLimit g n

theorem barley_normal_form (n : Nat) :
    requiresSplit .barley n ↔ pairFirst «rav-zera» .barley n := by
  unfold requiresSplit
  rw [two_batches]
  simp [pairFirst,withinLimit,handLimit]

theorem wheat_exception (n : Nat) :
    (requiresSplit .wheat n ∧ ¬pairFirst «rav-zera» .wheat n) ↔ n = 6 := by
  unfold requiresSplit
  rw [two_batches]
  simp [pairFirst,withinLimit,handLimit]
  omega

def packing (speaker : Person) (n k : Nat) :=
  speaker = «rav-zera» ∧ ∃ pairs single : Nat, single ≤ 1 ∧ pairs + single ≤ k ∧ n = 2*pairs + single ∧ withinLimit .barley 2

theorem optimal_pairs (n k : Nat) :
    packing «rav-zera» n k ↔ (n+1)/2 ≤ k := by
  constructor
  · rintro ⟨_,p,s,h,e,f,_⟩
    omega
  · intro h
    exact ⟨rfl,n/2,n%2,by omega,by omega,by omega,by simp [withinLimit,handLimit]⟩

end Talmud.ZeiraGrains
