import VerifiedTalmud.Catalog
/-! 41a:18. Record true for requiring a loss to the deposit and false for not requiring one. Rabbi Yoḥanan reports the reason for Levi’s view in the name of Rabbi Yose ben Nehorai. The model records positions, not that reason. -/
namespace Talmud.MisappropriationLossDispute
open Catalog

def words : List String := ["ומדרב", "סבר", "שליחות", "יד", "צריכה", "חסרון", "לוי", "סבר", "שליחות", "יד", "אינה", "צריכה", "חסרון", "מאי", "טעמא", "דלוי", "א\"ר", "יוחנן", "משום", "ר'", "יוסי", "בן", "נהוראי", "משונה", "שליחות", "יד", "האמורה", "בשומר", "שכר", "משליחות", "יד", "האמורה", "בשומר", "חנם"]

abbrev needsLoss (p : Person) : Option Bool := if p = «rav» then some true else if p = «levi-b-sisi» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ומדרב"]) else
  if p = «levi-b-sisi» then decide ((words.drop 6).take 1 = ["לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 1 = ["יוחנן"]) else
  if p = «rebbi-yose-b-rebbi-nahorai» then decide ((words.drop 20).take 3 = ["יוסי", "בן", "נהוראי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbi-nahorai» = true ∧
     (words.drop 2).take 11 = ["שליחות", "יד", "צריכה", "חסרון", "לוי", "סבר", "שליחות", "יד", "אינה", "צריכה", "חסרון"]) ∧
    (needsLoss «rav» = some true ∧ needsLoss «levi-b-sisi» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbi-nahorai» = true ∧
     (words.drop 23).take 11 = ["משונה", "שליחות", "יד", "האמורה", "בשומר", "שכר", "משליחות", "יד", "האמורה", "בשומר", "חנם"]) ∧
    (needsLoss «rav» ≠ needsLoss «levi-b-sisi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MisappropriationLossDispute
