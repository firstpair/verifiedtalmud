import VerifiedTalmud.Catalog
/-! 14b:7. Count slaughter, sprinkling, receiving and carrying once each. Levi is linked to Levi ben Sisi. A flag is true when that teaching is assigned to Rabbi. Rava gives one teaching to Rabbi and the other to the Rabbis, and this paragraph does not say which is which. -/
namespace Talmud.FourServicesAttribution
open Catalog

def words : List String := ["איני", "והא", "תני", "לוי", "ארבע", "עבודות", "אין", "מצטרפות", "לפיגול", "שחיטה", "וזריקה", "קבלה", "והולכה", "אמר", "רבא", "ל\"ק", "הא", "רבי", "הא", "רבנן"]

abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 3).take 1 = ["לוי"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  if p = «rabi» then decide ((words.drop 16).take 2 = ["הא", "רבי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 9 = ["ארבע", "עבודות", "אין", "מצטרפות", "לפיגול", "שחיטה", "וזריקה", "קבלה", "והולכה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 4 = ["הא", "רבי", "הא", "רבנן"]) ∧
    (fits a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FourServicesAttribution
