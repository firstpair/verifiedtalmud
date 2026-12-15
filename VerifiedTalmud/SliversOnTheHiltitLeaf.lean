import VerifiedTalmud.Catalog
/-! 40b:4. Model only the possibility introduced by finding slivers on the leaf. The answer presumes these slivers came with the plant. It leaves known admixture outside the case. -/
namespace Talmud.SliversOnTheHiltitLeaf
open Catalog

def words : List String := ["ועלה", "של", "חילתית:", "פשיטא", "לא", "נצרכה", "אלא", "לקרטין", "שבו", "מהו", "דתימא", "ניחוש", "דלמא", "מייתי", "ומערב", "ביה", "קמ\"ל", "דהא", "אישתרוקי", "היא", "דאישתרוק", "ואתא", "בהדה:"]

abbrev concern (slivers presumeMix : Bool) := slivers && presumeMix

theorem textualCase (s : Bool) :
    ((words.drop 4).take 5 = ["לא", "נצרכה", "אלא", "לקרטין", "שבו"] ∧
     (words.drop 9).take 7 = ["מהו", "דתימא", "ניחוש", "דלמא", "מייתי", "ומערב", "ביה"]) ∧
    (concern s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 16).take 7 = ["קמ\"ל", "דהא", "אישתרוקי", "היא", "דאישתרוק", "ואתא", "בהדה:"]) ∧
    (concern s true ≠ concern s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SliversOnTheHiltitLeaf
