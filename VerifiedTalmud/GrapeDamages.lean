import VerifiedTalmud.Catalog

namespace Talmud.GrapeDamages
open Catalog

/- SOURCE: Bava Batra 126a:6.
MODELING: Follow the clarification by Mar Ukva bar Hama of the double portion as compensation for damaged grapes. Use unit shares for the two brothers and values per ordinary share, with nonnegative loss. -/

def award (p : Person) (original : Nat) (proceeds : Nat) (damages : Nat) (share : Nat) := p=«mar-ukva-b-chama» ∧ proceeds+damages=original ∧ share=2*damages

theorem restoration (original : Nat) (proceeds : Nat) (damages : Nat) (share : Nat) : award «mar-ukva-b-chama» original proceeds damages share → 2*proceeds+share=2*original := by
  unfold award at *
  grind

theorem separatingTheReadings (original : Nat) (proceeds : Nat) (damages : Nat) (share : Nat) : award «mar-ukva-b-chama» original proceeds damages share → (share=2*proceeds ↔ original=2*proceeds) := by
  unfold award at *
  grind

end Talmud.GrapeDamages
