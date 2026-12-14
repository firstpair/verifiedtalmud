import VerifiedTalmud.Catalog
/-! 16b:3–4. The Mishnah counts none of the days spent there; days after he leaves and returns do count. The verse speaks of days in the plural, so the model requires at least two clean days. The speaker is abbreviated in the text and is not linked. -/
namespace Talmud.NazirVowInCemetery
open Catalog

def paragraph3 : List String := ["מתני׳", "מי", "שנזר", "והוא", "בבית", "הקברות", "אפי'", "היה", "שם", "ל'", "יום", "אין", "עולין", "לו", "מן", "המנין", "ואינו", "מביא", "קרבן", "טומאה", "יצא", "ונכנס", "עולין", "לו", "מן", "המנין", "ומביא", "קרבן", "טומאה"]
def paragraph4 : List String := ["ר\"א", "אומר", "לא", "בו", "ביום", "שנאמר", "(במדבר", "ו,", "יב)", "והימים", "הראשונים", "יפלו", "עד", "שיהו", "לו", "ימים", "ראשונים:"]

def words : List String := paragraph3 ++ paragraph4
abbrev counted (inCemetery : Bool) (days : Nat) : Nat := if inCemetery then 0 else days
abbrev forfeitsEarlierDays (clean : Nat) : Bool := decide (2 ≤ clean)

theorem textualCase  :
    ((words.drop 11).take 5 = ["אין", "עולין", "לו", "מן", "המנין"]) ∧
    (counted true 30 = 0 ∧ counted false 30 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 3 = ["והימים", "הראשונים", "יפלו"]) ∧
    (forfeitsEarlierDays 1 = false ∧ forfeitsEarlierDays 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NazirVowInCemetery
