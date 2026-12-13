import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 62b:21-23. Rava compares the shoe rule. The interlocutor proposes the shortcut instead. The name of the questioner varies.
MODEL: Compare the two proposed permission tests between the Temple Mount and the synagogue, with the latter permitting shoes but barring shortcuts.
-/
namespace Talmud.SynagogueAnalogyDispute
open Catalog

def test (v : Person) (shortcutAnalogy synagogue : Prop) := v=«rava» ∧ synagogue ∧ ¬shortcutAnalogy

theorem criterion (s : Prop) :
    (test «rava» False s ↔ test «rava» True s) ↔ ¬s := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) :
    (test «rava» a True ↔ test «rava» a False) ↔ a := by
  simp [test] at * <;> grind

end Talmud.SynagogueAnalogyDispute
