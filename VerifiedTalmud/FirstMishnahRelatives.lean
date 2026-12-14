import VerifiedTalmud.Catalog
/-! 27b:11. The flags mark an uncle, an uncle’s son and anyone fit to inherit. Rabbi Yose contrasts this earlier rule with the Mishnah of Rabbi Akiva. -/
namespace Talmud.FirstMishnahRelatives
open Catalog

def words : List String := ["א\"ר", "יוסי", "זו", "משנת", "רבי", "עקיבא", "אבל", "משנה", "ראשונה", "דודו", "ובן", "דודו", "וכל", "הראוי", "ליורשו", "וכל", "הקרוב", "לו", "באותה", "שעה"]

abbrev firstMishnah (uncle cousin heir : Bool) := uncle || cousin || heir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 1 = ["יוסי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 5).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 6 = ["דודו", "ובן", "דודו", "וכל", "הראוי", "ליורשו"]) ∧
    (firstMishnah a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 7 = ["זו", "משנת", "רבי", "עקיבא", "אבל", "משנה", "ראשונה"]) ∧
    (firstMishnah a b true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FirstMishnahRelatives
