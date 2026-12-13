import VerifiedTalmud.Catalog
/-! 115a:16-17. The shared distinction and different pairs of sources in these two reconciliations. -/
namespace Talmud.DimiAndAshiPurpose
open Catalog

inductive Pair where | twoBaraitot | mishnahBaraita deriving DecidableEq
def pairOf (p : Person) := if p = «rav-dimi» then Pair.twoBaraitot else Pair.mishnahBaraita
def distinction (p : Person) (ownPurpose : Bool) :=
  if p = «rav-dimi» ∨ p = «rav-ashi» then some ownPurpose else none

theorem sources  :
    pairOf «rav-dimi» ≠ pairOf «rav-ashi» := by decide

theorem shared (own : Bool) :
    distinction «rav-dimi» own = distinction «rav-ashi» own ∧ distinction «rav-ashi» own ≠ distinction «rav-dimi» (!own) := by cases own <;> decide

end Talmud.DimiAndAshiPurpose
