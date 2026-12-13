import VerifiedTalmud.Catalog
/-! 32b:2. SOURCE Bar Kappara’s six practices. MODELING separate ordinary division of the wick from the two-lamp case. -/
namespace Talmud.WickDistinctions
open Catalog

inductive Act where
  | twist | singe | cut | press | soak | separateByFlame
  deriving DecidableEq

def pairs : List (Act × Act) := [(.twist,.press),(.singe,.soak),(.cut,.separateByFlame)]
def strict (p : Person) (a : Act) := p = «bar-kappara» ∧ a ∈ pairs.map Prod.fst
def lenient (p : Person) (a : Act) := p = «bar-kappara» ∧ a ∈ pairs.map Prod.snd

theorem exhaustive (a : Act) : strict «bar-kappara» a ↔ ¬ lenient «bar-kappara» a := by
  cases a <;> simp [strict,lenient,pairs]

theorem splitCounts : (pairs.map Prod.fst).length = 3 ∧ (pairs.map Prod.snd).length = 3 ∧
    (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup := by decide

theorem contrast : strict «bar-kappara» .cut ∧ lenient «bar-kappara» .separateByFlame := by
  simp [strict,lenient,pairs]

end Talmud.WickDistinctions
