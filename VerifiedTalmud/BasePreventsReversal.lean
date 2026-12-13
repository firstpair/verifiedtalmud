import VerifiedTalmud.Catalog
/-! 51b:1-52a:1. The external altar has a base, the inner one lacks it. A destination must have a base. -/
namespace Talmud.BasePreventsReversal
open Catalog

inductive Altar where | outer | inner deriving DecidableEq
def hasBase : Altar → Bool
  | .outer => true
  | .inner => false
def reversed : Altar → Altar
  | .outer => .inner
  | .inner => .outer

theorem fails  :
    ¬ ∀ a, hasBase (reversed a) = true := by
  intro h
  have bad := h .outer
  contradiction

theorem forced (f : Altar → Altar) (h : ∀ a, hasBase (f a) = true) :
    ∀ a, f a = .outer := by
  intro a
  have ok := h a
  cases e : f a <;> simp_all [hasBase]

end Talmud.BasePreventsReversal
