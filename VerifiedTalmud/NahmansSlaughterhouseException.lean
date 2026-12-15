import VerifiedTalmud.Catalog
/-! 51b:6. Preparation denotes the specific slaughterhouse circumstance in the aligned text. This model concerns the legal presumption only. Hold the existence of an otherwise applicable ground for concern independent of the exception. -/
namespace Talmud.NahmansSlaughterhouseException
open Catalog

def words : List String := ["ואמר", "ר\"נ", "בית", "המטבחים", "אין", "בו", "משום", "ריסוקי", "אברים"]

abbrev teacher := «rav-nachman-b-yaakov»
abbrev concern (ordinaryGround preparation : Bool) := ordinaryGround && !preparation

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["ר\"נ"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 9 = ["ואמר", "ר\"נ", "בית", "המטבחים", "אין", "בו", "משום", "ריסוקי", "אברים"]) ∧
    (teacher = «rav-nachman-b-yaakov» ∧ concern g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 7 = ["בית", "המטבחים", "אין", "בו", "משום", "ריסוקי", "אברים"]) ∧
    (concern g true ≠ concern g false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.NahmansSlaughterhouseException
