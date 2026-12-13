import VerifiedTalmud.Catalog

namespace Talmud.FigAccount
open Catalog

/- SOURCE: Gittin 56a:13.
MODELING: Alternative account involving Marta. Represent only the partition of each batch into extracted liquid and discarded remainder, in common mass units. -/

def residue (p : Person) (figs : Nat) (juice : Nat) (rest : Nat) := p=«marta-the-daughter-of-boethus» ∧ figs=juice+rest ∧ 0<rest

theorem residualEvidence (figs : Nat) (juice : Nat) (rest : Nat) : residue «marta-the-daughter-of-boethus» figs juice rest → juice<figs := by
  unfold residue at *
  grind

theorem competingAccounts (figs : Nat) (juice : Nat) (rest : Nat) (j : Nat) (r : Nat) : residue «marta-the-daughter-of-boethus» figs juice rest → residue «marta-the-daughter-of-boethus» figs j r → juice<j → r<rest := by
  unfold residue at *
  grind

end Talmud.FigAccount
