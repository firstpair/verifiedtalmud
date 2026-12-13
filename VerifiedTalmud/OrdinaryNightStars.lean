import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryNightStars
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:1:9.
MODELING: Yose bar Abun requires three besides the singled-out star. Count daytime-visible stars and that star without duplication in the excluded set. Treat additional stars as eligible. -/

def threshold (p : Person) (ordinary : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ 3≤ordinary

theorem falsePositiveByTotal (ordinary : Nat) (excluded : Nat) (total : Nat) : total=ordinary+excluded → (3≤total ∧ ¬threshold «rebbi-yose-b-rebbu-abun» ordinary ↔ ordinary<3 ∧ 3-ordinary≤excluded) := by
  unfold threshold at *
  grind

theorem requiredAdditions (ordinary : Nat) (newStars : Nat) : ¬threshold «rebbi-yose-b-rebbu-abun» ordinary → (threshold «rebbi-yose-b-rebbu-abun» (ordinary+newStars) ↔ 3-ordinary≤newStars) := by
  unfold threshold at *
  grind

end Talmud.OrdinaryNightStars
