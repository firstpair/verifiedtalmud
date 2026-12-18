import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 50a:6–7. An individual offering that overrides refutes necessity. A communal one that does not override refutes sufficiency. Both contradict the proposed identification of ownership with priority. If a function of ownership alone fits both examples it must reverse ownership on this sample. This does not show that reversal is the general rule. -/
namespace Talmud.MeirAndTheTwoCounterexamplesToOwnership
open Catalog

def paragraph6 : List String := ["דתנן", "אמר", "לו", "ר\"מ", "והלא", "פר", "יום", "הכפורים", "וחביתי", "כהן", "גדול", "ופסח", "דקרבן", "יחיד", "הוא", "ודוחה", "את", "השבת", "ואת", "הטומאה", "לאו", "מכלל", "דאיכא", "למאן", "דאמר", "דצבור"]
def paragraph7 : List String := ["ולטעמיך", "דקתני", "אמר", "לו", "רבי", "יעקב", "והלא", "פר", "העלם", "דבר", "של", "צבור", "ושעירי", "עבודת", "כוכבים", "וחגיגה", "דקרבן", "צבור", "ואין", "דוחין", "לא", "את", "השבת", "ולא", "את", "הטומאה", "מכלל", "דאיכא", "למאן", "דאמר", "דיחיד"]

def words : List String := paragraph6 ++ paragraph7
def agrees (communal overrides : Bool) := communal == overrides

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((paragraph7.drop 4).take 2 = ["רבי", "יעקב"]) else
  false

theorem textualCase  :
    (participant «rabbi-yaakov-b-qorshai» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 8 = ["דקרבן", "יחיד", "הוא", "ודוחה", "את", "השבת", "ואת", "הטומאה"] ∧
     (words.drop 42).take 4 = ["דקרבן", "צבור", "ואין", "דוחין"]) ∧
    (agrees false true = false ∧ agrees true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool → Bool) :
    (participant «rabbi-yaakov-b-qorshai» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 3 = ["פר", "יום", "הכפורים"] ∧
     (words.drop 33).take 5 = ["פר", "העלם", "דבר", "של", "צבור"] ∧
     (words.drop 44).take 8 = ["ואין", "דוחין", "לא", "את", "השבת", "ולא", "את", "הטומאה"]) ∧
    (f false = true → f true = false → ∀ b, f b = !b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro hp hc b
  cases b <;> simp [hp, hc]

end Talmud.MeirAndTheTwoCounterexamplesToOwnership
