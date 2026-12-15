import VerifiedTalmud.Catalog
/-! 45a:16–18. Use twelve tribes and a normalized population of one hundred. Count only tribes with the required internal majority. Assume the communal threshold and test the required pairing of erroneous instruction with inadvertent action. -/
namespace Talmud.SevenTribesAndTheTwoMistakes
open Catalog

def paragraph16 : List String := ["(יחזקאל", "מה,", "כ)", "וכן", "תעשה", "בשבעה", "בחודש", "מאיש", "שוגה", "ומפתי", "וכפרתם", "את", "הבית", "שבעה"]
def paragraph17 : List String := ["אמר", "ר'", "יוחנן", "אלו", "שבעה", "שבטים", "שחטאו", "ואף", "על", "פי", "שאין", "רובה", "של", "קהל"]
def paragraph18 : List String := ["חודש", "אם", "חדשו", "ואמרו", "חלב", "מותר", "מאיש", "שוגה", "ומפתי", "מלמד", "שאין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev communal (tribes persons : Nat) := 6 < tribes ∨ 50 < persons
abbrev paired (court deed : Bool) := court && deed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 14 = ["אמר", "ר'", "יוחנן", "אלו", "שבעה", "שבטים", "שחטאו", "ואף", "על", "פי", "שאין", "רובה", "של", "קהל"]) ∧
    (p ≤ 50 → communal 7 p ∧ ¬ communal 6 p) := by
  refine ⟨by decide, ?_⟩
  unfold communal
  omega

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 10 = ["מלמד", "שאין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה"]) ∧
    (paired true d = d ∧ paired false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SevenTribesAndTheTwoMistakes
