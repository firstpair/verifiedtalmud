import VerifiedTalmud.Catalog
/-! 111a:2–3. DISPUTE Money and guilt offering initially held by different watches. Model the directions of transfer in the baraita, before qualifying the timing. -/
namespace Talmud.PriestlyWatchTransfer
open Catalog

inductive Watch where | joiarib | jedaiah deriving DecidableEq
def after (p : Option Person) (money animal : Watch) :=
  if p = some «rabbi-yehudah-b-ilai» then (animal,animal) else (money,money)

theorem agreement (m a : Watch) :
    after (some «rabbi-yehudah-b-ilai») m a = after none m a ↔ m = a := by cases m <;> cases a <;> decide

theorem initial :
    after (some «rabbi-yehudah-b-ilai») .jedaiah .joiarib = (.joiarib,.joiarib) ∧
    after none .jedaiah .joiarib = (.jedaiah,.jedaiah) := by decide

end Talmud.PriestlyWatchTransfer
