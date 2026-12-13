import VerifiedTalmud.Catalog
import VerifiedTalmud.Shema
/-! 2a:1–3. Reuse the Mishnah model of an ordered night with a common opening. Count integer ticks up to but excluding each announced deadline. These are not rulings on late fulfillment. -/
namespace Talmud.WatchGap
open Catalog

open Shema
def limitAt (n : Night) (p : Person) :=
  if p = «rabbi-eliezer-b-hyrcanus» then n.firstWatchEnd else if p = «rabban-gamliel» then n.dawn else n.midnight
def window (n : Night) (p : Person) := limitAt n p - n.opening
theorem gap (n : Night) :
    window n «rabban-gamliel» - window n «rabbi-eliezer-b-hyrcanus» =
      (n.midnight - n.firstWatchEnd) + (n.dawn - n.midnight) := by
  have := n.starts; have := n.early; have := n.late
  simp [window,limitAt,show «rabban-gamliel» ≠ «rabbi-eliezer-b-hyrcanus» by decide]; omega
theorem locate (n : Night) (t : Nat) :
    onTime n .dawn t ∧ ¬onTime n .firstWatch t ↔
      (limitAt n «rabbi-eliezer-b-hyrcanus» ≤ t ∧ t < n.midnight) ∨ (n.midnight ≤ t ∧ t < limitAt n «rabban-gamliel») := by
  have := n.starts; have := n.early; have := n.late
  simp [onTime,deadline,limitAt,show «rabban-gamliel» ≠ «rabbi-eliezer-b-hyrcanus» by decide]; omega
theorem minimum (n : Night) : window n «rabbi-eliezer-b-hyrcanus» + 2 ≤ window n «rabban-gamliel» := by
  have := n.early; have := n.late; have := gap n; omega

end Talmud.WatchGap
