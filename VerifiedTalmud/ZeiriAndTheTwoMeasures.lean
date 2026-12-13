import VerifiedTalmud.Catalog
/-! 50a:17–18. Represent the two measures in integral units. The final discussion questions the attribution to Rav Nahman, so the comparison does not depend on assigning the first report to him. For a positive total composed of integral units, only a total of one makes the two thresholds identical throughout the allowed range. -/
namespace Talmud.ZeiriAndTheTwoMeasures
open Catalog

def paragraph17 : List String := ["אמר", "זעירי", "חלחולת", "שניקבה", "כשרה", "הואיל", "ויריכים", "מעמידות", "אותה", "וכמה", "אמר", "רבי", "אילעי", "אמר", "רבי", "יוחנן", "מקום", "הדבק", "ברובו", "שלא", "במקום", "הדבק", "במשהו"]
def paragraph18 : List String := ["אמרוה", "רבנן", "קמיה", "דרבא", "משמיה", "דרב", "נחמן", "אמר", "לאו", "מי", "אמינא", "לכו", "לא", "תתלו", "ביה"]

def words : List String := paragraph17 ++ paragraph18
abbrev threshold (joined : Bool) (affected total : Nat) := if joined then total < 2*affected else 0 < affected

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 1).take 1 = ["זעירי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["דרבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 28).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (x n : Nat) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 3 = ["מקום", "הדבק", "ברובו"] ∧
     (words.drop 19).take 4 = ["שלא", "במקום", "הדבק", "במשהו"]) ∧
    ((threshold false x n ∧ ¬ threshold true x n) ↔ 0 < x ∧ 2*x ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [threshold]

theorem consequence (n : Nat) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 3 = ["מקום", "הדבק", "ברובו"] ∧
     (words.drop 35).take 3 = ["לא", "תתלו", "ביה"]) ∧
    (0 < n → ((∀ x, x ≤ n → (threshold true x n ↔ threshold false x n)) ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  intro hn; simp [threshold]; constructor
  · intro h; have e := h 1 hn; omega
  · intro h x hx; omega

end Talmud.ZeiriAndTheTwoMeasures
