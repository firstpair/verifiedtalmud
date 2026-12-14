import VerifiedTalmud.Catalog

namespace Talmud.SabbathAggregation
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 7:1:1.
MODELING: Compare counting one total, per Sabbath, or per work category with positive counts and no further separations. Kinds counts distinct categories rather than repetitions. -/

def three (days : Nat) (kinds : Nat) := 1≠days ∧ 1≠kinds ∧ days≠kinds

theorem separatingAllThree (days : Nat) (kinds : Nat) : 0<days → 0<kinds → (three days kinds ↔ 1<days ∧ 1<kinds ∧ days≠kinds) := by
  unfold three at *
  grind

theorem smallestEvidence (days : Nat) (kinds : Nat) : 0<days → 0<kinds → three days kinds → 3≤max days kinds := by
  unfold three at *
  grind

end Talmud.SabbathAggregation
