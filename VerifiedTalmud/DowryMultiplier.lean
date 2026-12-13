import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 104b:2. Yose distinguishes face value and customary doubling.
MODEL: exact whole amounts. Apply the reconciliation of Mareimar's
ruling in paragraph 4 only when the full amount was formally secured.
-/
namespace Talmud.DowryMultiplier
open Catalog

def localAmount (sage : Person) (doubled secured : Prop) (written due : Nat) :=
  sage = «rabbi-yose-b-chalafta» ∧
    ((doubled ∧ ¬secured ∧ written = 2*due) ∨ ((¬doubled ∨ secured) ∧ written = due))

theorem sameResult (w : Nat) (s : Prop) :
    (∃ a, localAmount «rabbi-yose-b-chalafta» True s w a ∧
      localAmount «rabbi-yose-b-chalafta» False s w a) ↔ s ∨ w=0 := by
  constructor
  · rintro ⟨a,h,k⟩
    simp [localAmount] at *
    grind
  · intro h
    exact ⟨w,by simp [localAmount]; grind⟩

theorem recoverCustom (s : Prop) (w a : Nat) (positive : 0<a)
    (h : localAmount «rabbi-yose-b-chalafta» s False w a) :
    (s ↔ a < w) ∧ w-a ≤ a := by
  simp [localAmount] at h
  grind

theorem securing (w x y : Nat)
    (h : localAmount «rabbi-yose-b-chalafta» True False w x)
    (k : localAmount «rabbi-yose-b-chalafta» True True w y) : y-x=x := by
  simp [localAmount] at *
  omega

end Talmud.DowryMultiplier
