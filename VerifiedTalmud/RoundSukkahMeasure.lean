import VerifiedTalmud.Catalog
/-! 7b:19–20. Rabbi Yoḥanan requires room for twenty-four people in the circumference. Multiply four cubits by four cubits. -/
namespace Talmud.RoundSukkahMeasure
open Catalog

def paragraph19 : List String := ["אמר", "ר'", "יוחנן", "סוכה", "העשויה", "ככבשן", "אם", "יש", "בהקיפה", "כדי", "לישב", "בה", "כ\"ד", "בני", "אדם", "כשרה", "ואם", "לאו", "פסולה"]
def paragraph20 : List String := ["כמאן", "כרבי", "דאמר", "כל", "סוכה", "שאין", "בה", "ארבע", "אמות", "על", "ארבע", "אמות", "פסולה"]

def words : List String := paragraph19 ++ paragraph20


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabi» then decide ((words.drop 20).take 1 = ["כרבי"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 10 = ["אם", "יש", "בהקיפה", "כדי", "לישב", "בה", "כ\"ד", "בני", "אדם", "כשרה"]) ∧
    (p = 23 → p < 24) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 26).take 5 = ["ארבע", "אמות", "על", "ארבע", "אמות"]) ∧
    (s = 4 → 4 * s = 16) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RoundSukkahMeasure
