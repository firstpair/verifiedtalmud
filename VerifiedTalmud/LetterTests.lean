import VerifiedTalmud.Catalog
/-! Menachot 29b:1–2. SOURCE: different tests for damage
to he and vav in two words. MODEL: an inconclusive observation is
not assigned a ruling. No metric for a child or a glyph is supplied. -/
namespace Talmud.LetterTests
open Catalog

def survives (judge : Person) (remaining small : Nat) :=
  judge=«rabbi-abba» ∧ small ≤ remaining

def accepts (judge petitioner : Person) (reading : String) :=
  judge=«rav-zera» ∧ petitioner=«rami-b-tamrei» ∧ reading="ויהרג"

theorem margin (n k : Nat) (repair : Nat) :
    survives «rabbi-abba» (n+repair) k ↔ k-n≤repair := by
  simp [survives]
  omega

theorem inclusive (n : Nat) : survives «rabbi-abba» (n+1) (n+1) ∧ ¬ survives «rabbi-abba» n (n+1) := by
  simp [survives]

theorem prefixWord (tail : String) :
    accepts «rav-zera» «rami-b-tamrei» ("ו" ++ tail) ↔ tail="יהרג" := by
  simp only [accepts, true_and]
  exact String.append_right_inj "ו" (t₂ := "יהרג")

theorem contrast (reading : String) (h : reading="ויהרג" ∨ reading="יהרג") :
    accepts «rav-zera» «rami-b-tamrei» reading ↔ reading≠"יהרג" := by
  rcases h with rfl|rfl <;> simp [accepts]

theorem otherRami (word : String) :
    ¬ accepts «rav-zera» «rami-bar-dikkulei» word := by
  simp +decide [accepts]

theorem independent (n k : Nat) :
    ∃ a b, accepts «rav-zera» «rami-b-tamrei» a ∧ ¬ accepts «rav-zera» «rami-b-tamrei» b ∧
      (survives «rabbi-abba» n k ↔ accepts «rav-zera» «rami-b-tamrei» (if k≤n then a else b)) := by
  refine ⟨"ויהרג","יהרג",?_⟩
  by_cases h : k≤n <;> simp [survives,accepts,h]

end Talmud.LetterTests
