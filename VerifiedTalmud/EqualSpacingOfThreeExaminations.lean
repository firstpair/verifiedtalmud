import VerifiedTalmud.Catalog
/-! 39a:4. Model Rav Nahman bar Yitzhak’s spacing requirement for three successive examinations in the allotted period. Use integer time units. Fix the first and last examination under the interpretation of Rabbi Hanina ben Antigonos. -/
namespace Talmud.EqualSpacingOfThreeExaminations
open Catalog

def words : List String := ["ר\"ח", "בן", "אנטיגנוס", "אומר:", "אמר", "רב", "נחמן", "בר", "יצחק", "ובלבד", "שיהו", "משולשים"]

abbrev spaced (a b c : Nat) := a < b ∧ b < c ∧ b - a = c - b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 0).take 3 = ["ר\"ח", "בן", "אנטיגנוס"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 5).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 8 = ["אמר", "רב", "נחמן", "בר", "יצחק", "ובלבד", "שיהו", "משולשים"]) ∧
    (a < b → b < c → (spaced a b c ↔ 2*b = a+c)) := by
  refine ⟨by decide, ?_⟩
  unfold spaced; omega

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 4 = ["ר\"ח", "בן", "אנטיגנוס", "אומר:"] ∧
     (words.drop 9).take 3 = ["ובלבד", "שיהו", "משולשים"]) ∧
    (spaced a b c → spaced a d c → b = d) := by
  refine ⟨by decide, ?_⟩
  unfold spaced; omega

end Talmud.EqualSpacingOfThreeExaminations
