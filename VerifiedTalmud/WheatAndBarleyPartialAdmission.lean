import VerifiedTalmud.Catalog
/-! 40b:6–7. The barley he admits was not claimed; the first flag marks that the claim includes what he admitted. Rabban Gamliel, who obligates him, is not modeled. When both were claimed and one admitted, the claim includes the admitted kind, so the inference from the mishna makes him liable, while the report exempts him. -/
namespace Talmud.WheatAndBarleyPartialAdmission
open Catalog

def paragraph6 : List String := ["ור'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "טענו", "חטין", "ושעורין", "והודה", "לו", "באחת", "מהן", "פטור", "והאמר", "ר'", "יצחק", "יישר", "וכן", "אמר", "רבי", "יוחנן", "אמוראי", "נינהו", "אליבא", "דר'", "יוחנן"]
def paragraph7 : List String := ["ת\"ש", "טענו", "חטין", "והודה", "לו", "בשעורין", "פטור", "ורבן", "גמליאל", "מחייב", "טעמא", "דטענו", "חטין", "והודה", "לו", "בשעורין", "הא", "חטין", "ושעורין", "והודה", "לו", "באחד", "מהן", "חייב"]

def words : List String := paragraph6 ++ paragraph7
abbrev liableByInference (claimIncludesAdmitted admitted : Bool) := claimIncludesAdmitted && admitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["חייא", "בר", "אבא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["יוחנן", "טענו", "חטין"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 17).take 2 = ["יצחק", "יישר"]) else
  if p = «rabban-gamliel» then decide ((words.drop 35).take 3 = ["ורבן", "גמליאל", "מחייב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 29).take 6 = ["טענו", "חטין", "והודה", "לו", "בשעורין", "פטור"]) ∧
    (liableByInference false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 7).take 8 = ["טענו", "חטין", "ושעורין", "והודה", "לו", "באחת", "מהן", "פטור"]) ∧
    (liableByInference true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WheatAndBarleyPartialAdmission
