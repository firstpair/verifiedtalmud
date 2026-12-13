import VerifiedTalmud.Catalog

namespace Talmud.OriginalJudges
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 8:5:1–3.
MODELING: Yohanan requires all three original judges. Model a panel of twenty-three including original and additional judges. Replacement preserves size but not the identity condition. -/

def originalJudges (p : Person) (original : Nat) (added : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (original+added=23 ∧ original=3)

theorem criterion (original : Nat) (added : Nat) (h : originalJudges «rabbi-yochanan-b-napacha» original added) : added=20 := by
  unfold originalJudges at *
  grind

theorem consequence (original : Nat) (added : Nat) (h : originalJudges «rabbi-yochanan-b-napacha» original added) : original-1+(added+1)=23 ∧ ¬originalJudges «rabbi-yochanan-b-napacha» (original-1) (added+1) := by
  unfold originalJudges at *
  grind

end Talmud.OriginalJudges
