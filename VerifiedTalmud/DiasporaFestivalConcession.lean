import VerifiedTalmud.Catalog
/-! 39b:10–11. A true flag marks the two festival days of the Diaspora. The proposal in this paragraph compares them with the days of Rosh HaShana. The record covers only the concession reported to Rav Sheshet. -/
namespace Talmud.DiasporaFestivalConcession
open Catalog

def paragraph10 : List String := ["א\"ר", "אסי", "ומאי", "קושיא", "דילמא", "הכי", "קאמר", "וכן", "היה", "ר'", "יוסי", "עושה", "איסור", "שני", "ימים", "טובים", "של", "גליות", "כשני", "ימים", "טובים", "של", "ראש", "השנה", "לרבנן", "דשרו"]
def paragraph11 : List String := ["אשכחיה", "רב", "ששת", "לרבה", "בר", "שמואל", "אמר", "ליה", "תני", "מר", "מידי", "בקדושות", "אמר", "ליה", "תנינא", "מודה", "רבי", "יוסי", "בשני", "ימים", "טובים", "של", "גליות", "אמר", "ליה", "אי", "משכחת", "להו", "לא", "תימא", "להו", "ולא", "מידי"]

def words : List String := paragraph10 ++ paragraph11
abbrev yosePermits (diaspora : Bool) := diaspora

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 28).take 1 = ["ששת"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 29).take 3 = ["לרבה", "בר", "שמואל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 1 = ["יוסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 8 = ["כשני", "ימים", "טובים", "של", "ראש", "השנה", "לרבנן", "דשרו"]) ∧
    (yosePermits a = yosePermits b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 41).take 8 = ["מודה", "רבי", "יוסי", "בשני", "ימים", "טובים", "של", "גליות"]) ∧
    (yosePermits d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DiasporaFestivalConcession
