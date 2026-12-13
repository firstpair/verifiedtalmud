import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 11a:7-8. At Jericho and Yavne the sages identify Hillel and Shmuel HaKatan respectively despite their generations being unworthy.
MODEL: Treat those identifications as hypotheses and personal and collective merit as necessary conditions only.
-/
namespace Talmud.WorthinessVersusGeneration
open Catalog

def test (v : Person) (p g m : Prop) := (v=«hillel» ∨ v=«shmuel-the-little») ∧ p ∧ ¬g ∧ (m → p ∧ g)

theorem criterion (p g m : Prop) (h : test «hillel» p g m) :
    ¬m ∧ ¬(p → m) := by
  simp [test,«hillel»,«shmuel-the-little»] at * <;> grind

theorem boundary (p g m q r u : Prop) (h : test «hillel» p g m) (k : test «shmuel-the-little» q r u) :
    ¬(m ∨ u) ∧ (p ∧ q) := by
  simp [test,«hillel»,«shmuel-the-little»] at * <;> grind

end Talmud.WorthinessVersusGeneration
