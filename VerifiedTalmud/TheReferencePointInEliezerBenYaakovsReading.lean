import VerifiedTalmud.Catalog
/-! 45b:18. On a line of whole units take the neck as origin n, following Eliezer ben Yaakov. The text leaves the numbered namesake unresolved. Use the same origin justified by the verse. The midpoint equation avoids division or rounding. -/
namespace Talmud.TheReferencePointInEliezerBenYaakovsReading
open Catalog

def words : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "ממקום", "שנעשה", "חלל", "מצוארו", "מאי", "טעמא", "דרבי", "אליעזר", "בן", "יעקב", "כדכתיב", "(יחזקאל", "כא,", "לד)", "לתת", "אותך", "אל", "צוארי", "חללי", "רשעים"]

abbrev distance (origin town : Nat) := (origin - town) + (town - origin)

theorem textualCase (n a b : Nat) :
    ((words.drop 5).take 4 = ["ממקום", "שנעשה", "חלל", "מצוארו"]) ∧
    (n ≤ a → a < b → distance n a < distance n b) := by
  refine ⟨by decide, ?_⟩
  unfold distance; omega

theorem consequence (n a b : Nat) :
    ((words.drop 19).take 6 = ["לתת", "אותך", "אל", "צוארי", "חללי", "רשעים"]) ∧
    (a ≤ n → n ≤ b → (distance n a = distance n b ↔ 2*n = a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold distance; omega

end Talmud.TheReferencePointInEliezerBenYaakovsReading
