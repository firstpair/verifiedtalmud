import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 3:1:1-2. Rabbi Mattaniah explains the sisters’ case through a pending bond without a definite sister prohibition.
MODEL: Test availability of levirate and necessity of release for otherwise eligible cases. A definite bar supersedes a pending conflict.
-/
namespace Talmud.SistersPendingBond
open Catalog

def test (v : Person) (pending definite mayMarry release : Prop) := v=«rebbi-mattaniah» ∧ (mayMarry ↔ ¬pending ∧ ¬definite) ∧ (release ↔ ¬definite)

theorem criterion (p d m r : Prop) (h : test «rebbi-mattaniah» p d m r) :
    (¬m ∧ r) ↔ p ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (p d m r : Prop) (h : test «rebbi-mattaniah» p d m r) :
    (m → r) ∧ (¬r → ¬m ∧ d) := by
  simp [test] at * <;> grind

end Talmud.SistersPendingBond
