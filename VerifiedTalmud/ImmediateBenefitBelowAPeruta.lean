import VerifiedTalmud.Catalog
/-! 8a:6–7. On Rav Naḥman’s account consider payment alone. The value flag means at least one peruta. Compare immediately useful grain or utensils with the value requirement. -/
namespace Talmud.ImmediateBenefitBelowAPeruta
open Catalog

def paragraph6 : List String := ["ולרב", "נחמן", "דאמר", "פירות", "לא", "עבדי", "חליפין", "מאי", "איכא", "למימר", "אלא", "לעולם", "דלית", "בהו", "שוה", "פרוטה", "ודקאמרת", "מאי", "איריא", "תבואה", "וכלים", "אפי'", "כסף", "נמי", "לא", "מיבעיא", "קאמר"]
def paragraph7 : List String := ["לא", "מיבעיא", "כסף", "דאי", "אית", "ביה", "שוה", "פרוטה", "אין", "אי", "לא", "לא", "אבל", "תבואה", "וכלים", "אימא", "מדמקרבא", "הנאתייהו", "גמר", "ומקני", "נפשיה", "קא", "משמע", "לן"]

def words : List String := paragraph6 ++ paragraph7
abbrev proposed (value useful : Bool) := value || useful
abbrev accepted (value : Bool) := value

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["ולרב", "נחמן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["ולרב", "נחמן", "דאמר", "פירות", "לא", "עבדי", "חליפין"] ∧
     (words.drop 10).take 6 = ["אלא", "לעולם", "דלית", "בהו", "שוה", "פרוטה"] ∧
     (words.drop 29).take 10 = ["כסף", "דאי", "אית", "ביה", "שוה", "פרוטה", "אין", "אי", "לא", "לא"]) ∧
    (accepted v = false ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 39).take 12 = ["אבל", "תבואה", "וכלים", "אימא", "מדמקרבא", "הנאתייהו", "גמר", "ומקני", "נפשיה", "קא", "משמע", "לן"]) ∧
    (proposed v u ≠ accepted v ↔ v = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases u <;> decide

end Talmud.ImmediateBenefitBelowAPeruta
