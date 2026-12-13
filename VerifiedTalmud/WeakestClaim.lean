import VerifiedTalmud.Catalog
/-! 84a:16–17. PARALLEL Compare the evidentiary and marriage-settlement readings for two claims with distinct dates. The later date models the weaker document as explained in the translation. -/
namespace Talmud.WeakestClaim
open Catalog

def chooseWife (p : Person) (w d : Nat) :=
  ((p = «rebbi-benjamin» ∨ p = «rabbi-yose-b-chanina») ∧ d < w) ∨ p = «rabbi-yochanan-b-napacha»

theorem parallel (w d : Nat) : chooseWife «rebbi-benjamin» w d ↔ chooseWife «rabbi-yose-b-chanina» w d := by
  have a : «rebbi-benjamin» ≠ «rabbi-yochanan-b-napacha» := by decide
  have b : «rabbi-yose-b-chanina» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [chooseWife,a,b]

theorem conflict (w d : Nat) (h : w ≠ d) :
    (chooseWife «rabbi-yochanan-b-napacha» w d ∧ ¬ chooseWife «rebbi-benjamin» w d) ↔ w < d := by
  have a : «rebbi-benjamin» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [chooseWife,a]
  omega

end Talmud.WeakestClaim
