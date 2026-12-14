import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48b:10–11. The flags record an explicit extension and an explicit exclusion. Without an exclusion, coverage follows the extension alone. A true flag marks a source that concerns the practice of later generations. The reply applies one limit to both proposed derivations. -/
namespace Talmud.GenerationsDerivationLimit
open Catalog

def paragraph10 : List String := ["א\"ל", "מר", "זוטרא", "בריה", "דרב", "טבי", "לרבינא", "ולר'", "יהודה", "מי", "ניחא", "למאי", "דאיתרבי", "איתרבי", "ומאי", "דלא", "איתרבי", "לא", "איתרבי"]
def paragraph11 : List String := ["וכי", "תימא", "אי", "לא", "מעטיה", "קרא", "הוה", "אמינא", "תיתי", "בבנין", "אב", "אם", "כן", "סמיכה", "גופה", "תיתי", "מבנין", "אב", "אלא", "מדורות", "לא", "גמרי'", "ה\"נ", "מדורות", "לא", "גמרינן"]

def words : List String := paragraph10 ++ paragraph11
abbrev covered (extended excluded : Bool) := extended && !excluded
abbrev derives (fromGenerations : Bool) := !fromGenerations

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-tavi» then decide ((words.drop 1).take 5 = ["מר", "זוטרא", "בריה", "דרב", "טבי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «mar-zutra-b-rav-tavi» = true ∧
     (words.drop 11).take 8 = ["למאי", "דאיתרבי", "איתרבי", "ומאי", "דלא", "איתרבי", "לא", "איתרבי"]) ∧
    (covered e false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (g : Bool) :
    (inPassage «mar-zutra-b-rav-tavi» = true ∧
     (words.drop 30).take 7 = ["אם", "כן", "סמיכה", "גופה", "תיתי", "מבנין", "אב"] ∧
     (words.drop 42).take 3 = ["מדורות", "לא", "גמרינן"]) ∧
    (derives g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GenerationsDerivationLimit
