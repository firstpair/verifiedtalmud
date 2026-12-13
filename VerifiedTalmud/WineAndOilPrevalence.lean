import VerifiedTalmud.Catalog

namespace Talmud.WineAndOilPrevalence
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:2:8.
MODELING: Compare the initial frequent-versus-infrequent answer with Hiyya bar Ada's relative-frequency correction using a common positive classification cutoff and comparable scores. -/

def initial (wine : Nat) (oil : Nat) (cutoff : Nat) := cutoff≤wine ∧ oil<cutoff

def corrected (wine : Nat) (oil : Nat) (cutoff : Nat) := cutoff≤oil ∧ oil<wine

theorem agreementInRanking (wine : Nat) (oil : Nat) (cutoff : Nat) : (initial wine oil cutoff ∨ corrected wine oil cutoff) → oil<wine ∧ ¬(initial wine oil cutoff ∧ corrected wine oil cutoff) := by
  unfold initial corrected at *
  grind

theorem completeAlternatives (wine : Nat) (oil : Nat) (cutoff : Nat) : cutoff≤wine → (initial wine oil cutoff ∨ corrected wine oil cutoff ↔ oil<wine) := by
  unfold initial corrected at *
  grind

end Talmud.WineAndOilPrevalence
