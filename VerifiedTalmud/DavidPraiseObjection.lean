import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 94a:4-6. Justice contrasts David’s praise with Hezekiah’s silence and the earth offers a substitute song.
MODEL: Test only the comparative objection. Assume David sang without appointment, and let a song by another count only if substitution is accepted. Removing an objection does not establish appointment.
-/
namespace Talmud.DavidPraiseObjection
open Catalog

def test (v w : Person) (h s a : Prop) := v=«king-david» ∧ w=«hezekiah» ∧ (¬h ∧ ¬(s ∧ a))

theorem criterion (h s a : Prop) :
    test «king-david» «hezekiah» h s False ∧ ¬test «king-david» «hezekiah» h s a ↔ ¬h ∧ s ∧ a := by
  simp [test,«king-david»,«hezekiah»] at * <;> grind

theorem boundary (h s a : Prop) (q : test «king-david» «hezekiah» h s a) :
    ¬test «king-david» «hezekiah» True s a ∧ (test «king-david» «hezekiah» h True a ↔ ¬a) := by
  simp [test,«king-david»,«hezekiah»] at * <;> grind

end Talmud.DavidPraiseObjection
