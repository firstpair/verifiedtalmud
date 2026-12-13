import VerifiedTalmud.Catalog
/-! 47a:15. Orient the exchange between Boaz and the redeemer. An absent name denotes the unnamed redeemer. -/
namespace Talmud.SandalDirection
open Catalog

def transfer (v : Option Person) :=
  if v = some «rabbi-yehudah-b-ilai» then (none,some «boaz») else (some «boaz»,none)

theorem reversal : (transfer (some «rabbi-yehudah-b-ilai»)).swap = transfer none := by simp [transfer]

theorem identify (v : Option Person) : (transfer v).2 = some «boaz» ↔ v = some «rabbi-yehudah-b-ilai» := by
  unfold transfer
  split <;> simp_all

end Talmud.SandalDirection
