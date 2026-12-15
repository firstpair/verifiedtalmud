import VerifiedTalmud.Catalog
/-! 11b:12. Record the reporter before the authority. The hypothetical principal is a separate role in their teaching. The words remaining after the attribution introduce the principal and his agent. The mandate itself follows on 12a. -/
namespace Talmud.WhoReportsTheAgentsInstruction
open Catalog

def words : List String := ["אמר", "ר'", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן", "האומר", "לשלוחו"]

abbrev report := («rav-yitzhak-b-yosef»,«rabbi-yochanan-b-napacha»)
abbrev caseOpening := words.drop 8

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 1).take 4 = ["ר'", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["אמר", "ר'", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן"]) ∧
    (report.1 = «rav-yitzhak-b-yosef» ∧ report.2 = «rabbi-yochanan-b-napacha» ∧ report.1 ≠ report.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 2 = ["האומר", "לשלוחו"]) ∧
    (caseOpening = ["האומר","לשלוחו"] ∧ caseOpening.drop 2 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoReportsTheAgentsInstruction
