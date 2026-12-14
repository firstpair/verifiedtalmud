import VerifiedTalmud.Catalog

namespace Talmud.OvernightPublicity
open Catalog

/- SOURCE: Yevamot 109a:6.
MODELING: Use a hypothetical publicity lag for a return in the evening. A report arrives in time only if known by the next morning. The passage does not quantify the lag. -/

def timely (night : Nat) (morning : Nat) (lag : Nat) := night+lag≤morning

theorem shortInterval (night : Nat) (morning : Nat) (lag : Nat) : night≤morning → (¬timely night morning lag ↔ morning-night<lag) := by
  unfold timely at *
  grind

theorem noGuarantee (night : Nat) (morning : Nat) : night<morning → timely night morning 1 ∧ ¬timely night morning (morning-night+1) := by
  unfold timely at *
  grind

end Talmud.OvernightPublicity
