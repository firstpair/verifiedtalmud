import VerifiedTalmud.Catalog

namespace Talmud.ColouredThreads
open Catalog

/- SOURCE: Shabbat 65a:15–16.
MODELING: Test the proposed explanation of the household practice. Ordinary strings have general permission. A distinct restriction on colorful strings can explain a refusal. -/

def fits (p : Person) (color : Prop) (special : Prop) (refuse : Prop) := p=«avuha-di-shmuel» ∧ (refuse ↔ color ∧ special)

theorem criterion (color : Prop) (special : Prop) (refuse : Prop) (h : refuse) : fits «avuha-di-shmuel» color special refuse ↔ color ∧ special := by
  unfold fits at *
  grind

theorem consequence (color : Prop) (refuse : Prop) : (fits «avuha-di-shmuel» color True refuse ↔ fits «avuha-di-shmuel» color False refuse) ↔ ¬color := by
  unfold fits at *
  grind

end Talmud.ColouredThreads
