import VerifiedTalmud.Catalog
/-! 3b:9–12. Assume both an omission and a subsequent positive command. Isolate the two proposed reasons for exemption. Compare only these proposed explanations. The example cannot identify the source when both conditions hold. -/
namespace Talmud.TwoExplanationsForTheLeftoverOffering
open Catalog

def paragraph9 : List String := ["רבי", "יוחנן", "סתמא", "אחרינא", "אשכח"]
def paragraph10 : List String := ["הי", "סתמא", "אילימא", "האי", "סתמא", "דתנן", "אבל", "המותיר", "בטהור", "והשובר", "בטמא", "אינו", "לוקה", "את", "הארבעים"]
def paragraph11 : List String := ["בשלמא", "שובר", "בטמא", "דכתיב", "(שמות", "יב,", "מו)", "ועצם", "לא", "תשברו", "בו", "בכשר", "ולא", "בפסול", "אבל", "המותיר", "בטהור", "מאי", "טעמא", "לאו", "משום", "דהוי", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]
def paragraph12 : List String := ["וממאי", "דר'", "יעקב", "היא", "דאמר", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו", "דלמא", "ר'", "יהודה", "היא", "ומשום", "דבא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "הא", "לאו", "הכי", "לקי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev exempt (yaakov omission corrective : Bool) := if yaakov then omission else corrective

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 55).take 2 = ["דר'", "יעקב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 67).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["רבי", "יוחנן", "סתמא", "אחרינא", "אשכח"] ∧
     (words.drop 12).take 2 = ["המותיר", "בטהור"] ∧
     (words.drop 47).take 7 = ["לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]) ∧
    (exempt y true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (o c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 54).take 4 = ["וממאי", "דר'", "יעקב", "היא"] ∧
     (words.drop 66).take 12 = ["דלמא", "ר'", "יהודה", "היא", "ומשום", "דבא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה"]) ∧
    (exempt true o c ≠ exempt false o c ↔ o ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

end Talmud.TwoExplanationsForTheLeftoverOffering
