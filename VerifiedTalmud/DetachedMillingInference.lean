import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 6:2:3. Rabbi Yose son of Rabbi Bun asks about milling and is answered by contrasting Syria with the Land.
MODEL: Restrict to the question about work with a gentile. Let s indicate Syria and d detached produce. A permission must satisfy both limits in the answer. Assume detached work in Syria sufficient.
-/
namespace Talmud.DetachedMillingInference
open Catalog

def test (v : Person) (s d p : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ ((p → s) ∧ (p → d) ∧ (s ∧ d → p))

theorem criterion (d p : Prop) :
    test «rebbi-yose-b-rebbu-abun» True d p ∧ test «rebbi-yose-b-rebbu-abun» False d p ↔ ¬d ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (s d : Prop) :
    test «rebbi-yose-b-rebbu-abun» s d False ∧ test «rebbi-yose-b-rebbu-abun» s (¬d) True ↔ s ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.DetachedMillingInference
