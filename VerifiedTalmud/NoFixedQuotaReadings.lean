import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:5:5. Jeremiah reads absence of a fixed number as absence of a statutory quota. Yose first takes it as inability to count, then cites the determinable case.
MODEL: Compare the two readings for a nonempty range of possible counts, assuming every integer between its endpoints is a live alternative.
-/
namespace Talmud.NoFixedQuotaReadings
open Catalog

def test (v : Person) (statutory quota : Prop) (low high : Nat) := v=«rabbi-yirmeyah» ∧ low≤high ∧ (statutory ∧ ¬quota ∨ ¬statutory ∧ low<high)

theorem criterion (q : Prop) (l h : Nat) :
    test «rabbi-yirmeyah» True q l h ∧ ¬test «rabbi-yirmeyah» False q l h ↔ ¬q ∧ l=h := by
  simp [test] at * <;> grind

theorem boundary (q : Prop) (l h k : Nat) (_h : test «rabbi-yirmeyah» False q l h) (_k : l+k≤h) :
    ¬test «rabbi-yirmeyah» False q (l+k) h ∧ test «rabbi-yirmeyah» True q (l+k) h ↔ k=h-l ∧ ¬q := by
  simp [test] at * <;> grind

end Talmud.NoFixedQuotaReadings
