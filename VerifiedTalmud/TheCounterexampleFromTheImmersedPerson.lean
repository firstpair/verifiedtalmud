import VerifiedTalmud.Catalog
/-! 29b:12–13. Index the successive degrees by natural numbers. The numerical successor does not itself justify the separate inference about transmission. Fix failure to transmit fourth-degree impurity. Food affected by a person who immersed that day nevertheless disqualifies teruma. -/
namespace Talmud.TheCounterexampleFromTheImmersedPerson
open Catalog

def paragraph12 : List String := ["שלישי", "לקודש", "מן", "התורה", "מנלן", "דכתיב", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "מי", "לא", "עסקינן", "דנגע", "בשני", "ואמר", "רחמנא", "לא", "יאכל", "רביעי", "מקל", "וחומר", "כדאמרן"]
def paragraph13 : List String := ["אמר", "ר'", "יוחנן", "טעם", "בריבי", "איני", "יודע", "מה", "הוא", "שהרי", "תשובתו", "בצדו", "אוכל", "הבא", "מחמת", "טבול", "יום", "יוכיח", "שפסול", "בתרומה", "ואינו", "עושה", "רביעי", "בקודש"]

def words : List String := paragraph12 ++ paragraph13
abbrev nextDegree (degree : Nat) := degree + 1
abbrev inference (disqualifies transmits : Bool) := !disqualifies || transmits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["שלישי", "לקודש", "מן", "התורה", "מנלן"] ∧
     (words.drop 16).take 5 = ["מי", "לא", "עסקינן", "דנגע", "בשני"] ∧
     (words.drop 25).take 4 = ["רביעי", "מקל", "וחומר", "כדאמרן"]) ∧
    (nextDegree 2 = 3 ∧ nextDegree 2 ≠ 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 7 = ["יוחנן", "טעם", "בריבי", "איני", "יודע", "מה", "הוא"] ∧
     (words.drop 41).take 12 = ["אוכל", "הבא", "מחמת", "טבול", "יום", "יוכיח", "שפסול", "בתרומה", "ואינו", "עושה", "רביעי", "בקודש"]) ∧
    (inference d false = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheCounterexampleFromTheImmersedPerson
