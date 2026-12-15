import VerifiedTalmud.Catalog
/-! 42b:14–15. The first flag marks that he acquired residence in the house’s walls while it was still day, the second that he is inside the house. Perhaps Rabbi Yehoshua and Rabbi Akiva count it as four cubits only then. Then the house is measured by its actual cubits, so the dispute says nothing about throwing beyond the limit. -/
namespace Talmud.HouseAsFourCubitsOnlyIfResidedByDay
open Catalog

def paragraph14 : List String := ["ורבי", "יהושע", "ור'", "עקיבא", "נמי", "ממאי", "דמשום", "דגזרי", "הוא", "דילמא", "משום", "דקא", "סברי", "כי", "אמרינן", "כל", "הבית", "כולו", "כארבע", "אמות", "דמי", "הני", "מילי", "היכא", "דשבת", "באויר", "מחיצות", "מבעוד", "יום"]
def paragraph15 : List String := ["אבל", "היכא", "דלא", "שבת", "באויר", "מחיצות", "מבעו\"י", "לא"]

def words : List String := paragraph14 ++ paragraph15
abbrev asFourCubits (residedByDay insideHouse : Bool) : Bool := residedByDay && insideHouse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 2 = ["ורבי", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["ור'", "עקיבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 8 = ["הני", "מילי", "היכא", "דשבת", "באויר", "מחיצות", "מבעוד", "יום"]) ∧
    (asFourCubits true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 6 = ["אבל", "היכא", "דלא", "שבת", "באויר", "מחיצות"]) ∧
    (asFourCubits false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HouseAsFourCubitsOnlyIfResidedByDay
