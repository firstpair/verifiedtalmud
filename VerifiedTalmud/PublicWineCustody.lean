import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:12:1. The open-house case distinguishes a mixed town from a town requiring a watchman, who may come and go.
MODEL: Track only the opening rule before the separate opinion and receipt case. Distinguish being assigned as watchman from continuous presence, which is not required.
-/
namespace Talmud.PublicWineCustody
open Catalog

def test (m a c : Prop) := (c → a) ∧ (m ∨ a)

theorem criterion (m a : Prop) :
    test m a False ∧ ¬test False a False ↔ m ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (m a : Prop) :
    test m a True ∧ test m a False ↔ a := by
  simp [test] at * <;> grind

end Talmud.PublicWineCustody
