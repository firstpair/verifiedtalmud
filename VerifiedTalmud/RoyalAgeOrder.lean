import VerifiedTalmud.Catalog

namespace Talmud.RoyalAgeOrder
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:24–25.
MODELING: Use the two-year age gap at a common date and first rank in kingship conditional on identifying the first in kingship as Jehoahaz. The English supplies an identification not explicit in the printed Hebrew here. Distinguish chronological seniority from accession priority. -/

def ages (p : Person) (younger : Nat) (elder : Nat) := p=«jehoiakim» ∧ elder=younger+2

def succession (p : Person) (jehoahazRank : Nat) (brotherRank : Nat) := p=«jehoahaz-of-judah» ∧ jehoahazRank=1 ∧ brotherRank>1

theorem reversedOrders (younger : Nat) (elder : Nat) (jehoahazRank : Nat) (brotherRank : Nat) : ages «jehoiakim» younger elder → succession «jehoahaz-of-judah» jehoahazRank brotherRank → younger<elder ∧ jehoahazRank<brotherRank ∧ ¬(elder>younger → brotherRank<jehoahazRank) := by
  unfold ages succession at *
  grind

theorem persistentSeniority (younger : Nat) (elder later : Nat) : ages «jehoiakim» younger elder → elder+later-(younger+later)=2 := by
  unfold ages at *
  grind

end Talmud.RoyalAgeOrder
