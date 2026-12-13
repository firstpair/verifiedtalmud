import VerifiedTalmud.Catalog
/-! 44a:16–18. COUNT Compare the three counts of positive commands as numbers only. -/
namespace Talmud.PositiveCounts
open Catalog

def counts (p : Person) (bands fringes blessing : Nat) :=
  p = «rav-sheshet» ∧ bands = 8 ∧ fringes = 5 ∧ blessing = 3

theorem partition (a b c : Nat) (h : counts «rav-sheshet» a b c) :
    a = b + c ∧ c < b ∧ b < a := by unfold counts at h; omega

theorem double (a b c : Nat) (h : counts «rav-sheshet» a b c) :
    a+b+c = 2*a ∧ a-b = c := by
  have := partition a b c h; omega

end Talmud.PositiveCounts
