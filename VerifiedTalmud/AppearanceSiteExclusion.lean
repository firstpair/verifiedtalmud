import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:1:17. Rabbi Zeira infers appearance in the courtyard from the impure person’s exemption.
MODEL: Read the question about entry to the Mount rhetorically as permitting it. Assume Mount and courtyard exhaust options and that exemption here tracks inability to reach the required site.
-/
namespace Talmud.AppearanceSiteExclusion
open Catalog

def test (v : Person) (m c e : Prop) := v=«rav-zera» ∧ ((e → ¬((m ∧ c) ∨ ¬m)))

theorem criterion (m c e : Prop) (q : test «rav-zera» m c e) (h : e) :
    m ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c e : Prop) :
    test «rav-zera» True c e ∧ ¬test «rav-zera» False c e ↔ e ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.AppearanceSiteExclusion
