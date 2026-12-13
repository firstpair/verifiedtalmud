import VerifiedTalmud.Catalog

namespace Talmud.CrownAccounting
open Catalog

/- SOURCE: Shabbat 88a:7.
MODELING: Use Simai's two crowns per recipient. Compare with the reported 1,200,000 removers assuming one crown removed by each. Do not infer the distribution independently of this assumption. -/

def pairs (p : Person) (recipients : Nat) (crowns : Nat) := p=«rebbi-simai» ∧ crowns=2*recipients

def oneEach (crowns : Nat) (removers : Nat) := removers=crowns

theorem impliedRecipients (recipients : Nat) (crowns : Nat) : pairs «rebbi-simai» recipients crowns → oneEach crowns 1200000 → recipients=600000 := by
  unfold pairs oneEach at *
  grind

theorem noEqualCrewForSingles (recipients : Nat) (crowns : Nat) (removers : Nat) : pairs «rebbi-simai» recipients crowns → oneEach crowns removers → 0<recipients → recipients<removers ∧ removers-recipients=recipients := by
  unfold pairs oneEach at *
  grind

end Talmud.CrownAccounting
