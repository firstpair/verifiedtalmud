import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7a:7–9. Compare only the two opinions about eating with milk. Use false for the cluster and true for the ovary. Keep the baraita’s attribution open. -/
namespace Talmud.AttachedEggsAndTheOvary
open Catalog

def paragraph7 : List String := ["גופא", "השוחט", "את", "התרנגולת", "ומצא", "בה", "ביצים", "גמורות", "מותרות", "לאכלן", "בחלב", "ר'", "יעקב", "אומר", "אם", "היו", "מעורות", "בגידין", "אסורות"]
def paragraph8 : List String := ["מאן", "תנא", "להא", "דת\"ר", "האוכל", "מנבלת", "עוף", "טהור", "מן", "השלל", "של", "ביצים", "מן", "העצמות", "ומן", "הגידין", "ומן", "הבשר", "שנתלש", "מן", "החי", "טהור"]
def paragraph9 : List String := ["מן", "האשכול", "של", "ביצים", "מן", "הקורקבן", "ובני", "מעיין", "או", "שהמחה", "את", "החלב", "וגמעו", "טמא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev withMilk (formed attached strict : Bool) := formed && !(attached && strict)
abbrev carcassCase (ovary : Bool) := if ovary then "טמא" else "טהור"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-beitzah-7a» then decide ((words.drop 12).take 1 = ["יעקב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yaakov-beitzah-7a» = true ∧
     (words.drop 6).take 5 = ["ביצים", "גמורות", "מותרות", "לאכלן", "בחלב"] ∧
     (words.drop 12).take 7 = ["יעקב", "אומר", "אם", "היו", "מעורות", "בגידין", "אסורות"]) ∧
    (withMilk true a false ≠ withMilk true a true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yaakov-beitzah-7a» = true ∧
     (words.drop 27).take 4 = ["מן", "השלל", "של", "ביצים"] ∧
     (words.drop 38).take 3 = ["מן", "החי", "טהור"] ∧
     (words.drop 41).take 4 = ["מן", "האשכול", "של", "ביצים"] ∧
     (words.drop 54).take 1 = ["טמא"]) ∧
    (carcassCase o = "טמא" ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AttachedEggsAndTheOvary
