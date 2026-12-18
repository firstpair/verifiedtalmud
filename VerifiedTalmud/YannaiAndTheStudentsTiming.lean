import VerifiedTalmud.Catalog
/-! 5b:1. Moed Katan 5a:24 names Yannai and describes the student who questioned him ordinarily and refrained on the festival Sabbath. The final flag selects that occasion. Yannai applies the psalm to his student. Compare both settings with any one constant answer about whether the student asks. -/
namespace Talmud.YannaiAndTheStudentsTiming
open Catalog

def words : List String := ["קרי", "עליה", "(תהלים", "נ,", "כג)", "ושם", "דרך", "אראנו", "בישע", "אלהים"]

def context5ap24 : List String := ["רבי", "ינאי", "הוה", "ליה", "ההוא", "תלמידא", "דכל", "יומא", "הוה", "מקשי", "ליה", "בשבתא", "דריגלא", "לא", "הוה", "מקשי", "ליה"]
abbrev practice1880 (ordinary festival isFestival : Bool) := if isFestival then festival else ordinary
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((context5ap24.drop 0).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 2 = ["קרי", "עליה"] ∧
     (words.drop 5).take 2 = ["ושם", "דרך"]) ∧
    ((practice1880 a b false = true ∧ practice1880 a b true = false) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 7).take 3 = ["אראנו", "בישע", "אלהים"]) ∧
    (((practice1880 a b false = true ∧ practice1880 a b true = true) ∨ (practice1880 a b false = false ∧ practice1880 a b true = false)) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YannaiAndTheStudentsTiming
