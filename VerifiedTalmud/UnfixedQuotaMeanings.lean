import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 19:4:2. Rabbi Yirmeyah distinguishes lack of a prescribed quota while Rabbi Yose speaks of inability to determine the number.
MODEL: Compare legal quota and practical countability as separate facts. Do not rely on the bracketed English reconstruction of the later concession.
-/
namespace Talmud.UnfixedQuotaMeanings
open Catalog

def test (v : Person) (q k u : Prop) := v=«rabbi-yirmeyah» ∧ ((¬u ∧ ¬q) ∨ (u ∧ ¬k))

theorem criterion (q k : Prop) :
    test «rabbi-yirmeyah» q k False ∧ ¬test «rabbi-yirmeyah» q k True ↔ ¬q ∧ k := by
  simp [test] at * <;> grind

theorem boundary (q k : Prop) :
    (test «rabbi-yirmeyah» q k True ↔ test «rabbi-yirmeyah» q k False) ↔ (q ↔ k) := by
  simp [test] at * <;> grind

end Talmud.UnfixedQuotaMeanings
