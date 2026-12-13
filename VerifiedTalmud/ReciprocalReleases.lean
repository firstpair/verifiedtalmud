import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalReleases
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:9:1–2.
MODELING: Use the Hebrew’s cross-pairing after each family supplies a release. Contrast the regular Israelite sequence with the alternative after two preliminary releases in one family. Leave the priestly exception outside the count. -/

def reciprocalReleases (regular : Nat) (earlyPair : Nat) (releases : Nat) (unions : Nat) := releases=2*regular+3*earlyPair ∧ unions=2*regular+earlyPair

theorem criterion (regular : Nat) (earlyPair : Nat) (releases : Nat) (unions : Nat) (h : reciprocalReleases regular earlyPair releases unions) : releases+unions=4*(regular+earlyPair) := by
  unfold reciprocalReleases at *
  grind

theorem consequence (regular : Nat) (earlyPair : Nat) (releases : Nat) (unions : Nat) (h : reciprocalReleases regular earlyPair releases unions) : releases-unions=2*earlyPair := by
  unfold reciprocalReleases at *
  grind

end Talmud.ReciprocalReleases
