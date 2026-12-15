import VerifiedTalmud.Catalog
/-! 19b:9–10. Compare the stated lists for Purim. A second Adar exists only in a leap year. The proposed shared obligations are a hypothesis. Assume the relevant acts were performed in the first month exactly when observed is true. -/
namespace Talmud.MessengersForTheSecondAdar
open Catalog

def paragraph9 : List String := ["ועל", "כסליו", "מפני", "חנוכה", "ועל", "אדר", "מפני", "הפורים:", "ואילו", "נתעברה", "השנה", "יוצאין", "אף", "על", "אדר", "שני", "מפני", "הפורים", "לא", "קתני", "מתניתין", "דלא", "כר'", "דתניא", "רבי", "אומר", "אם", "נתעברה", "השנה", "יוצאין", "אף", "על", "אדר", "השני", "מפני", "הפורים"]
def paragraph10 : List String := ["לימא", "בהא", "קמיפלגי", "דמר", "סבר", "כל", "מצות", "הנוהגות", "בשני", "נוהגות", "בראשון", "ומר", "סבר", "כל", "מצות", "הנוהגות", "בשני", "אין", "נוהגות", "בראשון"]

def words : List String := paragraph9 ++ paragraph10
abbrev extraTrip (leap nasi : Bool) := leap && nasi
abbrev firstSuffices (shared observed : Bool) := shared && observed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 24).take 1 = ["רבי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 12 = ["ואילו", "נתעברה", "השנה", "יוצאין", "אף", "על", "אדר", "שני", "מפני", "הפורים", "לא", "קתני"] ∧
     (words.drop 24).take 12 = ["רבי", "אומר", "אם", "נתעברה", "השנה", "יוצאין", "אף", "על", "אדר", "השני", "מפני", "הפורים"]) ∧
    (extraTrip l true ≠ extraTrip l false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 36).take 3 = ["לימא", "בהא", "קמיפלגי"] ∧
     (words.drop 41).take 6 = ["כל", "מצות", "הנוהגות", "בשני", "נוהגות", "בראשון"]) ∧
    (firstSuffices s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.MessengersForTheSecondAdar
