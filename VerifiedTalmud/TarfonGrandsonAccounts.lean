import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 85a:14-15. Rabbi’s offer is followed by repentance. Reports differ between marriage followed by divorce and no marriage.
MODEL: Treat the two narrative alternatives as exhaustive for comparison, with no later remarriage.
-/
namespace Talmud.TarfonGrandsonAccounts
open Catalog

def test (v : Person) (repented married divorced : Prop) := v=«rabi» ∧ repented ∧ (married ∧ divorced ∨ ¬married ∧ ¬divorced)

theorem criterion (r m d : Prop) (_h : test «rabi» r m d) :
    r ∧ ¬(m ∧ ¬d) := by
  simp [test] at * <;> grind

theorem boundary (r m d : Prop) (_h : test «rabi» r m d) :
    test «rabi» r (¬m) (¬d) ∧ ¬test «rabi» r (¬m) d := by
  simp [test] at * <;> grind

end Talmud.TarfonGrandsonAccounts
