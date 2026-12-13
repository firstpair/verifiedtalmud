import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 7:3:13. Rabbi’s purchasing decision follows testimony of sowing after New Year and produce appearing before the fast.
MODEL: Let time zero mark the end of the holiday. Assume the reported sowing date and nonnegative growth duration. Test whether observed availability compels a pre-boundary origin, not actual botany.
-/
namespace Talmud.PostSabbaticalRadishEvidence
open Catalog

def test (v : Person) (s g t f : Nat) := v=«rabi» ∧ (s+g=t ∧ t<f)

theorem criterion (s g t f : Nat) (q : test «rabi» s g t f) :
    s<f ∧ g<f ∧ g≤t := by
  simp [test] at * <;> omega

theorem boundary (g t f : Nat) (q : t<f) :
    test «rabi» (t-g) g t f ↔ g≤t := by
  simp [test] at * <;> omega

end Talmud.PostSabbaticalRadishEvidence
