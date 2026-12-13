import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 9b:13-14. Rabbi locates Samson’s first wrongdoing in Gaza despite the earlier Timnah episode.
MODEL: Limit the chronology to the two episodes and leave the reason for excluding Timnah unspecified, since the English explanation expands the reply.
-/
namespace Talmud.GazaChronologyReply
open Catalog

def test (v w : Person) (t g : Nat) (a : Prop) := v=«rabi» ∧ w=«samson» ∧ (a → g≤t)

theorem criterion (t g : Nat) (h : t<g) (a : Prop) :
    test «rabi» «samson» t g a ↔ ¬a := by
  simp [test,«rabi»,«samson»] at * <;> grind

theorem boundary (t g : Nat) :
    test «rabi» «samson» t g True ∧ ¬test «rabi» «samson» g t True ↔ g<t := by
  simp [test,«rabi»,«samson»] at * <;> grind

end Talmud.GazaChronologyReply
