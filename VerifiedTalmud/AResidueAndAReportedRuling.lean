import VerifiedTalmud.Catalog
/-! 35b:12–15. Model the observation as the presence of uncurdled liquid from whey or an admixture. Separate the content of Rabbi Yohanan’s statement from the pragmatic question raised about its wording. Leave the identity of Kahana unnumbered. -/
namespace Talmud.AResidueAndAReportedRuling
open Catalog

def paragraph12 : List String := ["אי", "דקא", "בעי", "לגבינה", "ה\"נ", "הכא", "במאי", "עסקינן", "דקא", "בעי", "ליה", "לכמכא"]
def paragraph13 : List String := ["ונשקול", "מיניה", "קלי", "וניקום", "כיון", "דבטהור", "נמי", "איכא", "נסיובי", "דלא", "קיימי", "ליכא", "למיקם", "עלה", "דמילתא"]
def paragraph14 : List String := ["ואב\"א", "אפי'", "תימא", "דקבעי", "לה", "לגבינה", "איכא", "דקאי", "ביני", "אטפי:"]
def paragraph15 : List String := ["והפת:", "א\"ר", "כהנא", "א\"ר", "יוחנן", "פת", "לא", "הותרה", "בב\"ד", "מכלל", "דאיכא", "מאן", "דשרי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev liquid (whey admixture : Bool) := whey || admixture
abbrev report (courtPermission _dissent : Bool) := !courtPermission

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 4 = ["ונשקול", "מיניה", "קלי", "וניקום"] ∧
     (words.drop 16).take 7 = ["כיון", "דבטהור", "נמי", "איכא", "נסיובי", "דלא", "קיימי"]) ∧
    (liquid w true = liquid w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 12 = ["א\"ר", "כהנא", "א\"ר", "יוחנן", "פת", "לא", "הותרה", "בב\"ד", "מכלל", "דאיכא", "מאן", "דשרי"]) ∧
    (report false false = true ∧ report false true = true ∧ report true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AResidueAndAReportedRuling
