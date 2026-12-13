import VerifiedTalmud.Catalog
/-! 2a:1. EXCEPTION Use the listed directions of transactions during the three days. Distinguish collecting a debt from paying one. -/
namespace Talmud.TimingBeforeFestival
open Catalog

inductive Deal where | trade | lendItem | borrowItem | lendMoney | borrowMoney | pay | collect deriving DecidableEq
def allowed (p : Option Person) (d : Deal) := p = some «rabbi-yehudah-b-ilai» ∧ d = .collect

theorem exception (d : Deal) :
    (allowed (some «rabbi-yehudah-b-ilai») d ∧ ¬allowed none d) ↔ d = .collect := by simp [allowed]

theorem directions : allowed (some «rabbi-yehudah-b-ilai») .collect ∧ ¬allowed (some «rabbi-yehudah-b-ilai») .pay ∧
    ¬allowed (some «rabbi-yehudah-b-ilai») .lendMoney ∧ ¬allowed (some «rabbi-yehudah-b-ilai») .borrowMoney := by simp [allowed]

end Talmud.TimingBeforeFestival
