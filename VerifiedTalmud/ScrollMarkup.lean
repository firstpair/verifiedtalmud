import VerifiedTalmud.Catalog

namespace Talmud.ScrollMarkup
open Catalog

/- SOURCE: Bava Kamma 115a:25–27.
MODELING: Generalize the eighty-dinar purchase and forty-dinar markup, assuming full recovery. Compare who initially pays the markup to the final buyer and who later recovers it. -/

def payout (p : Person) (cost gain owner seller : Nat) :=
 (p=abaye ∧ owner=cost ∧ seller=gain) ∨ (p=rava ∧ owner=cost+gain ∧ seller=0)

theorem total (p : Person) (a b c d : Nat) (h : payout p a b c d) : c+d=a+b := by
  unfold payout at *
  grind

theorem shift (a b x y u v : Nat) (h : payout abaye a b x y) (k : payout rava a b u v) : u=x+b ∧ y=v+b := by
  have ne : abaye≠rava := by decide
  unfold payout at *; grind

theorem same (a b x y : Nat) (h : payout abaye a b x y) : payout rava a b x y ↔ b=0 := by
  have ne : abaye≠rava := by decide
  unfold payout at *; grind

end Talmud.ScrollMarkup
