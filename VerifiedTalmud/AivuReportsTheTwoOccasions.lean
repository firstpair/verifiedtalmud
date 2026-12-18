import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.MorningAndEveningWithoutBurden
/-! 33a:19. Rabbi Aivu reports Rabbi Yannai. The content follows at 33b:1, one opportunity to stand before a teacher in each of the morning and evening periods. Aivu has no patronymic in this report. Read alongside the reply at 33b:2. With exactly one due occasion, avoiding the encounter when feasible can still spare the student a burden. Count the occasion first, then test avoidability. -/
namespace Talmud.AivuReportsTheTwoOccasions
open Catalog

def words : List String := ["א\"ר", "אייבו", "אמר", "ר'", "ינאי"]

abbrev count1494 := Talmud.MorningAndEveningWithoutBurden.opportunities
abbrev burden1494 := Talmud.MorningAndEveningWithoutBurden.avoidableBurden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aivu-kiddushin-33a» then decide ((words.drop 1).take 1 = ["אייבו"]) else
  if p = «rabbi-yannai» then decide ((words.drop 3).take 2 = ["ר'", "ינאי"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «rabbi-aivu-kiddushin-33a» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 5 = ["א\"ר", "אייבו", "אמר", "ר'", "ינאי"]) ∧
    (count1494 m e ≤ 2 ∧ (count1494 m e = 2 ↔ m = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (m e a : Bool) :
    (inPassage «rabbi-aivu-kiddushin-33a» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 5 = ["א\"ר", "אייבו", "אמר", "ר'", "ינאי"]) ∧
    (count1494 m e = 1 → (burden1494 (m || e) a = a)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> cases a <;> decide

end Talmud.AivuReportsTheTwoOccasions
